#!/usr/bin/env python3
"""Enforced Axiom Gate & Source Hygiene Audit for erdos23-lean4-reduction.

Verifies:
1. Zero occurrences of `sorry`, `admit`, `axiom`, or `native_decide` in Lean code
   across `Erdos23/` and `OMAReductions/` (comment- and string-aware scan).
2. Every `#print axioms` output across `Erdos23/Interface.lean` (20 declarations)
   and internal module audits (14 declarations) is present and depends strictly on
   the allowlist `{propext, Classical.choice, Quot.sound}`.
3. Records deterministic reproducibility metadata: `lean-toolchain`,
   `lake-manifest.json` SHA-256, and project Lean source-tree SHA-256.
"""

from __future__ import annotations

import argparse
import hashlib
import os
import pathlib
import re
import shutil
import subprocess
import sys

ALLOWED_AXIOMS: frozenset[str] = frozenset(
    {"propext", "Classical.choice", "Quot.sound"}
)

FORBIDDEN_TOKENS: tuple[str, ...] = ("sorry", "admit", "axiom", "native_decide")
FORBIDDEN_RE = re.compile(r"\b(" + "|".join(FORBIDDEN_TOKENS) + r")\b")

EXPECTED_INTERFACE_DECLS: tuple[str, ...] = (
    "Erdos23.Interface.HalfCut.sol_r2",
    "Erdos23.Interface.HalfCut.sol_r2_h1_r1",
    "Erdos23.Interface.erdos23_of_four_leaves",
    "Erdos23.Interface.leaf3_of_non_balanced_and_no_residual",
    "Erdos23.Interface.erdos23_of_four_leaves_and_balanced_residual",
    "Erdos23.Interface.erdos23_of_four_leaves_sharpened",
    "Erdos23.Interface.indep_cut_295",
    "Erdos23.Interface.erdos23_gap_of_indep_ge_295",
    "Erdos23.Interface.erdos23_gap_of_clebsch_hom",
    "Erdos23.Interface.erdos23_gap_of_petersen_hom",
    "Erdos23.Interface.erdos23_gap_of_grotzsch_hom",
    "Erdos23.Interface.erdos23_gap_of_wagner_hom",
    "Erdos23.Interface.density_of_block_cover",
    "Erdos23.Interface.density_of_r4_template",
    "Erdos23.Interface.leaf3_no_block_cover",
    "Erdos23.Interface.leaf3_no_r4_template",
    "Erdos23.Interface.balanced_3col_leaf3_counterexample_in_residual",
    "Erdos23.Interface.balanced_3col_leaf3_H1_reduction",
    "Erdos23.Interface.leaf3_H1_of_balanced_3col_and_no_residual",
    "Erdos23.Interface.leaf3_of_balanced_3col_assumption",
)

EXPECTED_INTERNAL_DECLS: tuple[str, ...] = (
    "Erdos23EdgeBlockCover.density_of_r4_template",
    "Leaf3Subcases.erdos23_gap_of_indep_ge_295",
    "Leaf3Subcases.erdos23_gap_of_clebsch_hom",
    "Leaf3Subcases.erdos23_gap_of_petersen_hom",
    "Leaf3Subcases.erdos23_gap_of_grotzsch_hom",
    "Leaf3Subcases.erdos23_gap_of_wagner_hom",
    "Erdos23ThreeColOptHalfNS.same_color_pair_min_add_overlap_le",
    "Erdos23ThreeColSD.same_color_pair_min_le_of_sd_over_cap",
    "Erdos23ThreeColBalancedMaster.isBipartite_to_leaf3_cut",
    "Erdos23ThreeColBalancedMaster.ns_avg_bipartite_le",
    "Erdos23ThreeColBalancedMaster.same_col_nonedge_ns_pair_avg_bipartite_le",
    "Erdos23ThreeColBalancedMaster.balanced_3col_leaf3_counterexample_in_residual",
    "Erdos23ThreeColBalancedMaster.balanced_3col_leaf3_H1_reduction",
    "Erdos23ThreeColBalancedMaster.leaf3_H1_of_balanced_3col_and_no_residual",
)

DEPENDS_RE = re.compile(
    r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]",
    re.DOTALL,
)
NO_AXIOMS_RE = re.compile(
    r"'([^']+)'\s+does not depend on any axioms\b",
)


def strip_lean_comments_and_strings(text: str) -> str:
    """Strip Lean 4 comments (`--`, nested `/- ... -/`) and string literals.

    Preserves newline characters so line numbers in stripped output match the
    original source file one-to-one.
    """
    out: list[str] = []
    i = 0
    n = len(text)
    block_depth = 0
    in_line_comment = False
    in_string = False

    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""

        if in_line_comment:
            if ch == "\n":
                in_line_comment = False
                out.append("\n")
            else:
                out.append(" ")
            i += 1
        elif block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
        elif in_string:
            if ch == "\\" and i + 1 < n:
                out.append("\n" if nxt == "\n" else "  ")
                i += 2
            elif ch == '"':
                in_string = False
                out.append(" ")
                i += 1
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
        else:
            if ch == "-" and nxt == "-":
                in_line_comment = True
                out.append("  ")
                i += 2
            elif ch == "/" and nxt == "-":
                block_depth = 1
                out.append("  ")
                i += 2
            elif ch == '"':
                in_string = True
                out.append(" ")
                i += 1
            else:
                out.append(ch)
                i += 1

    return "".join(out)


def collect_lean_files(root: pathlib.Path) -> list[pathlib.Path]:
    """Return all `.lean` files under `Erdos23/` and `OMAReductions/`, POSIX-sorted."""
    files: list[pathlib.Path] = []
    for subdir in ("Erdos23", "OMAReductions"):
        d = root / subdir
        if not d.is_dir():
            raise FileNotFoundError(f"Expected Lean directory not found: {d}")
        files.extend(d.rglob("*.lean"))
    files.sort(key=lambda p: p.relative_to(root).as_posix())
    return files


def scan_lean_sources(root: pathlib.Path, files: list[pathlib.Path]) -> list[str]:
    """Scan all project Lean files for forbidden tokens outside comments/strings."""
    violations: list[str] = []
    for path in files:
        rel = path.relative_to(root).as_posix()
        raw = path.read_text(encoding="utf-8")
        stripped = strip_lean_comments_and_strings(raw)
        for lineno, line in enumerate(stripped.splitlines(), 1):
            for m in FORBIDDEN_RE.finditer(line):
                violations.append(f"{rel}:{lineno}: forbidden token '{m.group(1)}'")
    return violations


def compute_metadata(root: pathlib.Path, files: list[pathlib.Path]) -> dict[str, str | int]:
    """Compute toolchain, `lake-manifest.json` SHA-256, and Lean tree SHA-256."""
    toolchain_path = root / "lean-toolchain"
    manifest_path = root / "lake-manifest.json"
    if not toolchain_path.is_file():
        raise FileNotFoundError(f"Missing lean-toolchain: {toolchain_path}")
    if not manifest_path.is_file():
        raise FileNotFoundError(f"Missing lake-manifest.json: {manifest_path}")

    toolchain = toolchain_path.read_text(encoding="utf-8").strip()
    manifest_sha256 = hashlib.sha256(manifest_path.read_bytes()).hexdigest()

    tree_manifest = hashlib.sha256()
    total_lines = 0
    for path in files:
        data = path.read_bytes()
        file_sha = hashlib.sha256(data).hexdigest()
        rel = path.relative_to(root).as_posix()
        tree_manifest.update(f"{file_sha}  {rel}\n".encode("utf-8"))
        total_lines += len(data.decode("utf-8").splitlines())

    return {
        "toolchain": toolchain,
        "manifest_sha256": manifest_sha256,
        "lean_tree_sha256": tree_manifest.hexdigest(),
        "lean_file_count": len(files),
        "lean_line_count": total_lines,
    }


def resolve_lake_binary() -> str:
    """Locate the `lake` executable on PATH or under `~/.elan/bin`."""
    lake = shutil.which("lake")
    if lake:
        return lake
    fallback = pathlib.Path.home() / ".elan" / "bin" / "lake"
    if fallback.is_file():
        return str(fallback)
    raise FileNotFoundError("Could not find `lake` binary on PATH or ~/.elan/bin/lake")


def run_lake_build(root: pathlib.Path, clean: bool) -> str:
    """Run `lake build --wfail` (optionally cleaning project artifacts first)."""
    lake = resolve_lake_binary()
    if clean:
        for rel in (
            ".lake/build/lib/lean/Erdos23",
            ".lake/build/lib/lean/OMAReductions",
        ):
            target_dir = root / rel
            if target_dir.exists():
                shutil.rmtree(target_dir)
        cmd = [lake, "build", "--wfail", "Erdos23.Interface"]
    else:
        # Requesting each module that contains `#print axioms` plus the full
        # `OMAReductions` library ensures Lake replays all 34 axiom diagnostics
        # even when `.olean` caches are already warm.
        cmd = [
            lake,
            "build",
            "--wfail",
            "Erdos23.Statements",
            "Erdos23.«erdos23-edge-block-cover»",
            "Erdos23.«erdos23-leaf3-subcase»",
            "Erdos23.«erdos23-3col-balanced-master»",
            "Erdos23.Interface",
            "OMAReductions",
        ]

    env = os.environ.copy()
    env.setdefault("PATH", "")
    elan_bin = str(pathlib.Path.home() / ".elan" / "bin")
    if elan_bin not in env["PATH"].split(os.pathsep):
        env["PATH"] = f"{elan_bin}{os.pathsep}{env['PATH']}"

    proc = subprocess.run(
        cmd,
        cwd=root,
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    combined = (proc.stdout or "") + ("\n" + proc.stderr if proc.stderr else "")
    if proc.returncode != 0:
        raise RuntimeError(
            f"Command {' '.join(cmd)} failed with exit code {proc.returncode}:\n{combined.strip()}"
        )
    return combined


def parse_axiom_outputs(transcript: str) -> tuple[dict[str, set[str]], list[str]]:
    """Parse all `#print axioms` diagnostics from Lean/Lake output."""
    parsed: dict[str, set[str]] = {}
    parse_errors: list[str] = []

    for m in DEPENDS_RE.finditer(transcript):
        decl = m.group(1).strip()
        raw_axioms = m.group(2)
        items = [tok.strip() for tok in raw_axioms.split(",") if tok.strip()]
        if not items:
            parse_errors.append(
                f"Declaration '{decl}' matched 'depends on axioms: []' with empty list"
            )
            continue
        parsed.setdefault(decl, set()).update(items)

    for m in NO_AXIOMS_RE.finditer(transcript):
        decl = m.group(1).strip()
        parsed.setdefault(decl, set())

    return parsed, parse_errors


def audit_declarations(
    parsed: dict[str, set[str]],
) -> tuple[list[str], list[str], set[str]]:
    """Verify expected declarations are present and all observed axioms are allowlisted."""
    missing: list[str] = []
    disallowed: list[str] = []
    observed_axioms: set[str] = set()

    expected_all = EXPECTED_INTERFACE_DECLS + EXPECTED_INTERNAL_DECLS
    for decl in expected_all:
        if decl not in parsed:
            missing.append(decl)

    for decl, axioms in sorted(parsed.items()):
        observed_axioms.update(axioms)
        extra = sorted(axioms - ALLOWED_AXIOMS)
        if extra:
            disallowed.append(
                f"{decl}: disallowed axiom(s) {extra} (observed: {sorted(axioms)})"
            )

    return missing, disallowed, observed_axioms


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Enforced Lean 4 axiom allowlist and source-hygiene gate."
    )
    parser.add_argument(
        "--root",
        type=pathlib.Path,
        default=pathlib.Path(__file__).resolve().parent.parent,
        help="Repository root directory (defaults to parent of scripts/).",
    )
    parser.add_argument(
        "--clean",
        action="store_true",
        help="Remove .lake/build/lib/lean/{Erdos23,OMAReductions} and rebuild cleanly.",
    )
    parser.add_argument(
        "--log",
        type=pathlib.Path,
        default=None,
        help="Audit an existing compiler transcript file instead of invoking lake.",
    )
    args = parser.parse_args(argv)
    root = args.root.resolve()

    if args.clean and args.log is not None:
        print("ERROR: --clean and --log are mutually exclusive.", file=sys.stderr)
        return 2

    try:
        lean_files = collect_lean_files(root)
        meta = compute_metadata(root, lean_files)
    except Exception as exc:  # noqa: BLE001
        print(f"ERROR: {exc}", file=sys.stderr)
        return 2

    violations = scan_lean_sources(root, lean_files)

    mode = "log" if args.log is not None else ("clean-rebuild" if args.clean else "lake-build")
    try:
        if args.log is not None:
            log_path = args.log if args.log.is_absolute() else (root / args.log)
            if not log_path.is_file():
                print(f"ERROR: Log file not found: {log_path}", file=sys.stderr)
                return 2
            transcript = log_path.read_text(encoding="utf-8")
        else:
            transcript = run_lake_build(root, clean=args.clean)
    except Exception as exc:  # noqa: BLE001
        print(f"ERROR: {exc}", file=sys.stderr)
        return 1

    parsed, parse_errors = parse_axiom_outputs(transcript)
    missing, disallowed, observed_axioms = audit_declarations(parsed)

    iface_ok = sum(1 for d in EXPECTED_INTERFACE_DECLS if d in parsed)
    internal_ok = sum(1 for d in EXPECTED_INTERNAL_DECLS if d in parsed)
    total_expected = len(EXPECTED_INTERFACE_DECLS) + len(EXPECTED_INTERNAL_DECLS)

    print("=== Erdos23 Lean 4 Axiom & Hygiene Gate ===")
    print(f"Mode:                     {mode}")
    print(f"Toolchain:                {meta['toolchain']}")
    print(f"lake-manifest.json SHA256:{' '}{meta['manifest_sha256']}")
    print(f"Lean tree SHA256:         {meta['lean_tree_sha256']}")
    print(
        f"Lean sources scanned:     {meta['lean_file_count']} files "
        f"({meta['lean_line_count']} lines)"
    )
    print(f"Forbidden token hits:     {len(violations)} (sorry/admit/axiom/native_decide)")
    print(f"Interface declarations:   {iface_ok}/{len(EXPECTED_INTERFACE_DECLS)}")
    print(f"Internal module audits:   {internal_ok}/{len(EXPECTED_INTERNAL_DECLS)}")
    print(f"Total expected audited:   {iface_ok + internal_ok}/{total_expected}")
    print(f"Total parsed prints:      {len(parsed)}")
    print(f"Allowlist:                {sorted(ALLOWED_AXIOMS)}")
    print(f"Observed axioms union:    {sorted(observed_axioms)}")

    failed = False
    if violations:
        failed = True
        print("\nFAIL: Forbidden source token(s) detected:", file=sys.stderr)
        for v in violations:
            print(f"  - {v}", file=sys.stderr)

    if parse_errors:
        failed = True
        print("\nFAIL: Axiom output parse error(s):", file=sys.stderr)
        for err in parse_errors:
            print(f"  - {err}", file=sys.stderr)

    if missing:
        failed = True
        print(f"\nFAIL: Missing {len(missing)} expected #print axioms declaration(s):", file=sys.stderr)
        for decl in missing:
            print(f"  - {decl}", file=sys.stderr)

    if disallowed:
        failed = True
        print(f"\nFAIL: Non-allowlisted axiom(s) detected in {len(disallowed)} declaration(s):", file=sys.stderr)
        for item in disallowed:
            print(f"  - {item}", file=sys.stderr)

    if failed:
        return 1

    print(
        f"\nPASS: All {total_expected} expected declarations "
        f"({len(EXPECTED_INTERFACE_DECLS)} Interface + {len(EXPECTED_INTERNAL_DECLS)} internal) "
        "verified strictly within {propext, Classical.choice, Quot.sound} with 0 forbidden tokens."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
