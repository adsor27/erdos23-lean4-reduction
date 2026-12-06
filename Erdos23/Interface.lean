import Erdos23.Statements
import OMAReductions.R_Erdos23_erdos_23_R2
import OMAReductions.R_Erdos23_erdos_23_R2_H1_R1
import OMAReductions.R_Erdos23_erdos_23_R2_H1_R1_H1_R1
import OMAReductions.R_Erdos23_erdos_23_R2_H1_R1_H1_R1_H1_R1
import OMAReductions.R_Erdos23_erdos_23_R2_H1_R1_H1_R1_H2_R1
import Erdos23.«erdos23-3col-balanced-master»
import Erdos23.«erdos23-leaf3-subcase»
import Erdos23.«erdos23-edge-block-cover»

/-!
# Canonical TCB-0 Interface for Erdős Problem #23

Single repository entry point importing `Erdos23.Statements`, all five
`OMAReductions` modules (completing the four-leaf reduction pipeline internally),
and the three `Erdos23` Leaf-3 subcase and balanced 3-color modules.

Namespaces are never opened simultaneously across conflicting helper modules;
every exported declaration lives cleanly inside `Erdos23.Interface`, and
`#print axioms` at the end of this file audits every headline theorem under
Lean 4's standard TCB-0 axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace Erdos23.Interface

section
open SimpleGraph Finset
open scoped Classical

/-! ## Section 1: Self-Contained Half-Cut Bound (`H2` closures for `R2` and `R2_H1_R1`) -/

namespace HalfCut

lemma e23_same_iff {V : Type} (S : Finset V) (u v : V) :
    (∀ x ∈ s(u, v), ∀ y ∈ s(u, v), (x ∈ S ↔ y ∈ S)) ↔ (u ∈ S ↔ v ∈ S) := by
  simp only [Sym2.mem_iff]
  constructor
  · intro h
    exact h u (Or.inl rfl) v (Or.inr rfl)
  · rintro h x (rfl | rfl) y (rfl | rfl) <;> tauto

lemma e23_half_count {V : Type} [Fintype V] [DecidableEq V] (u v : V) (huv : u ≠ v) :
    2 * ((Finset.univ : Finset (Finset V)).filter (fun S => (u ∈ S ↔ v ∈ S))).card =
      2 ^ Fintype.card V := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Finset V)))
    (fun S => (u ∈ S ↔ v ∈ S))
  rw [Finset.card_univ, Fintype.card_finset] at hsplit
  have heq : ((Finset.univ : Finset (Finset V)).filter (fun S => (u ∈ S ↔ v ∈ S))).card =
      ((Finset.univ : Finset (Finset V)).filter (fun S => ¬ (u ∈ S ↔ v ∈ S))).card := by
    apply Finset.card_nbij' (fun S => symmDiff S {u}) (fun S => symmDiff S {u})
    · intro S hS
      simp only [Finset.coe_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq] at hS ⊢
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, huv.symm, not_true_eq_false,
        and_false, false_or, true_and, and_true, not_false_eq_true] at hS ⊢
      tauto
    · intro S hS
      simp only [Finset.coe_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq] at hS ⊢
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, huv.symm, not_true_eq_false,
        and_false, false_or, true_and, and_true, not_false_eq_true] at hS ⊢
      tauto
    · intro S _
      exact symmDiff_symmDiff_cancel_right {u} S
    · intro S _
      exact symmDiff_symmDiff_cancel_right {u} S
  omega

lemma e23_maxcut {V : Type} [Fintype V] [DecidableEq V] (E : Finset (Sym2 V))
    (hE : ∀ e ∈ E, ¬ e.IsDiag) :
    ∃ S : Finset V, 2 * (E.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card ≤ E.card := by
  classical
  by_contra hcon
  simp only [not_exists, not_le] at hcon
  have hsum : ∑ S : Finset V, 2 * (E.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card
      = ∑ e ∈ E, 2 * ((Finset.univ : Finset (Finset V)).filter
          (fun S => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card := by
    simp only [Finset.card_filter, Finset.mul_sum]
    exact Finset.sum_comm
  have hval : ∀ e ∈ E, 2 * ((Finset.univ : Finset (Finset V)).filter
      (fun S => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card = 2 ^ Fintype.card V := by
    intro e he
    induction e using Sym2.ind with
    | h u v =>
      have huv : u ≠ v := fun h => hE _ he (Sym2.mk_isDiag_iff.mpr h)
      simp_rw [e23_same_iff]
      exact e23_half_count u v huv
  rw [Finset.sum_congr rfl hval, Finset.sum_const, smul_eq_mul] at hsum
  have hlt : ∑ _S : Finset V, E.card <
      ∑ S : Finset V, 2 * (E.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun S _ => hcon S)
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_finset, smul_eq_mul] at hlt
  rw [mul_comm] at hlt
  exact lt_irrefl _ hlt

/-- Elementary max-cut theorem discharging `OMA.R_Erdos23_erdos_23_R2.H2`
    (`∃ S, #(same-side edges) ≤ #E / 2`). -/
theorem sol_r2 : OMA.R_Erdos23_erdos_23_R2.H2 := by
  intro V _ G
  classical
  obtain ⟨S, hS⟩ := e23_maxcut G.edgeFinset
    (fun e he => G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp he))
  refine ⟨S, ?_⟩
  rw [Nat.le_div_iff_mul_le two_pos, mul_comm]
  convert hS using 3

/-- Same elementary max-cut theorem discharging `OMA.R_Erdos23_erdos_23_R2_H1_R1.H2`. -/
theorem sol_r2_h1_r1 : OMA.R_Erdos23_erdos_23_R2_H1_R1.H2 := sol_r2

end HalfCut

/-! ## Section 2: Canonical Target, Four-Leaf, and Residual Predicates -/

/-- Canonical Erdős Problem #23 statement (`Erdos23.Statements.general`). -/
abbrev Erdos23Conjecture : Prop := Erdos23.Statements.general

/-- Leaf 1: lower-density non-3-colorable maximal triangle-free graphs
    (`443 n² < 200 e` and `2 e ≤ 5 n²`, `n ≥ 2`). -/
abbrev Leaf1 : Prop := OMA.R_Erdos23_erdos_23_R2_H1_R1_H1_R1_H1_R1.H1

/-- Leaf 2: lower-middle non-3-colorable maximal triangle-free graphs
    (`5 n² < 2 e ≤ 6 n² + 4`, `n ≥ 2`). -/
abbrev Leaf2 : Prop := OMA.R_Erdos23_erdos_23_R2_H1_R1_H1_R1_H1_R1.H2

/-- Leaf 3: middle-density maximal triangle-free graphs
    (`3 n² + 2 < e < 4 n²`, `∃ v, 8 deg(v) ≤ 15 n`). -/
abbrev Leaf3 : Prop := OMA.R_Erdos23_erdos_23_R2_H1_R1_H1_R1_H2_R1.H1

/-- Leaf 4: upper-middle maximal triangle-free graphs
    (`4 n² ≤ e < 5 n²`, `∃ v, 8 deg(v) ≤ 15 n`). -/
abbrev Leaf4 : Prop := OMA.R_Erdos23_erdos_23_R2_H1_R1_H1_R1_H2_R1.H2

/-- The 13-conjunct open residual predicate for balanced 3-colorable graphs in Leaf 3. -/
abbrev BalancedLeaf3OpenResidual := @Erdos23ThreeColBalancedMaster.BalancedLeaf3OpenResidual

/-- Statement that no balanced 3-colorable Leaf-3 graph satisfies `BalancedLeaf3OpenResidual`. -/
def BalancedLeaf3NoResidual : Prop :=
  ∀ (n m : ℕ) (V : Type) [Fintype V], Fintype.card V = 5 * n →
    ∀ (G : SimpleGraph V), G.CliqueFree 3 →
    (∀ L : SimpleGraph V, G ≤ L → L.CliqueFree 3 → L = G) →
    3 * n ^ 2 + 2 < G.edgeFinset.card → G.edgeFinset.card < 4 * n ^ 2 →
    (∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) → I.card < 3 * n) →
    (∃ v : V, 8 * G.degree v ≤ 15 * n) →
    (∀ u v : V, u ≠ v → ¬ G.Adj u v → ∃ w : V, G.Adj u w ∧ G.Adj v w) →
    (∀ v : V, n ^ 2 + ∑ u ∈ G.neighborFinset v, G.degree u < G.edgeFinset.card) →
    (∀ u v : V, G.Adj u v →
      5 * n ^ 2 + 5 + ∑ a ∈ G.neighborFinset u, G.degree a +
        ∑ b ∈ G.neighborFinset v, G.degree b ≤ 3 * G.edgeFinset.card) →
    (∀ W1 W2 : Finset V, Disjoint W1 W2 → ∀ b1 b2 : V → Bool,
      (∀ x ∈ W1, ∀ y ∈ W1, G.Adj x y → b1 x ≠ b1 y) →
      (∀ x ∈ W2, ∀ y ∈ W2, G.Adj x y → b2 x ≠ b2 y) →
      2 * n ^ 2 + 1 + (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ W1)).card +
        (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ W2)).card < G.edgeFinset.card) →
    (∃ a b c d e : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a) →
    (¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x) →
    ∀ (col : V → Fin 3), (∀ x y, G.Adj x y → col x ≠ col y) →
    (∀ i : Fin 3, ((Finset.univ : Finset V).filter (fun v => col v = i)).card = m) →
    ¬ BalancedLeaf3OpenResidual G n m col

/-- Leaf 3 restricted to graphs admitting no balanced (equal-class) 3-coloring. -/
def Leaf3NonBalanced3Col : Prop :=
  ∀ (n : ℕ) (V : Type) [Fintype V], Fintype.card V = 5 * n →
    ∀ (G : SimpleGraph V), G.CliqueFree 3 →
      (∀ L : SimpleGraph V, G ≤ L → L.CliqueFree 3 → L = G) →
      3 * n ^ 2 + 2 < G.edgeFinset.card → G.edgeFinset.card < 4 * n ^ 2 →
      (∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) → I.card < 3 * n) →
      (∃ v : V, 8 * G.degree v ≤ 15 * n) →
      (∀ u v : V, u ≠ v → ¬ G.Adj u v → ∃ w : V, G.Adj u w ∧ G.Adj v w) →
      (∀ v : V, n ^ 2 + ∑ u ∈ G.neighborFinset v, G.degree u < G.edgeFinset.card) →
      (∀ u v : V, G.Adj u v →
        5 * n ^ 2 + 5 + ∑ a ∈ G.neighborFinset u, G.degree a +
          ∑ b ∈ G.neighborFinset v, G.degree b ≤ 3 * G.edgeFinset.card) →
      (∀ W1 W2 : Finset V, Disjoint W1 W2 → ∀ b1 b2 : V → Bool,
        (∀ x ∈ W1, ∀ y ∈ W1, G.Adj x y → b1 x ≠ b1 y) →
        (∀ x ∈ W2, ∀ y ∈ W2, G.Adj x y → b2 x ≠ b2 y) →
        2 * n ^ 2 + 1 + (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ W1)).card +
          (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ W2)).card < G.edgeFinset.card) →
      (∃ a b c d e : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a) →
      (¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x) →
      (¬ ∃ (m : ℕ) (col : V → Fin 3),
        (∀ x y, G.Adj x y → col x ≠ col y) ∧
        (∀ i : Fin 3, ((Finset.univ : Finset V).filter (fun v => col v = i)).card = m)) →
      ∃ S : Finset V,
        (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card ≤ n ^ 2

/-- Leaf 3 outside balanced 3-colorable graphs, further restricted by the formally
    discharged Leaf-3 exclusions (`α < 2.95 n`, no Clebsch / Petersen / Grötzsch /
    Wagner homomorphisms, no 2-pair disjoint block cover, and no `r4` template). -/
def Leaf3NonBalanced3ColSharpened : Prop :=
  ∀ (n : ℕ) (V : Type) [Fintype V], Fintype.card V = 5 * n →
    ∀ (G : SimpleGraph V), G.CliqueFree 3 →
      (∀ L : SimpleGraph V, G ≤ L → L.CliqueFree 3 → L = G) →
      3 * n ^ 2 + 2 < G.edgeFinset.card → G.edgeFinset.card < 4 * n ^ 2 →
      (∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) → I.card < 3 * n) →
      (∃ v : V, 8 * G.degree v ≤ 15 * n) →
      (∀ u v : V, u ≠ v → ¬ G.Adj u v → ∃ w : V, G.Adj u w ∧ G.Adj v w) →
      (∀ v : V, n ^ 2 + ∑ u ∈ G.neighborFinset v, G.degree u < G.edgeFinset.card) →
      (∀ u v : V, G.Adj u v →
        5 * n ^ 2 + 5 + ∑ a ∈ G.neighborFinset u, G.degree a +
          ∑ b ∈ G.neighborFinset v, G.degree b ≤ 3 * G.edgeFinset.card) →
      (∀ W1 W2 : Finset V, Disjoint W1 W2 → ∀ b1 b2 : V → Bool,
        (∀ x ∈ W1, ∀ y ∈ W1, G.Adj x y → b1 x ≠ b1 y) →
        (∀ x ∈ W2, ∀ y ∈ W2, G.Adj x y → b2 x ≠ b2 y) →
        2 * n ^ 2 + 1 + (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ W1)).card +
          (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ W2)).card < G.edgeFinset.card) →
      (∃ a b c d e : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a) →
      (¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x) →
      (¬ ∃ (m : ℕ) (col : V → Fin 3),
        (∀ x y, G.Adj x y → col x ≠ col y) ∧
        (∀ i : Fin 3, ((Finset.univ : Finset V).filter (fun v => col v = i)).card = m)) →
      (∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) → 20 * I.card < 59 * n) →
      (¬ ∃ f : V → Fin 16, ∀ x y, G.Adj x y →
        (f x).val ^^^ (f y).val = 1 ∨ (f x).val ^^^ (f y).val = 2 ∨
        (f x).val ^^^ (f y).val = 4 ∨ (f x).val ^^^ (f y).val = 8 ∨
        (f x).val ^^^ (f y).val = 15) →
      (¬ ∃ f : V → Fin 8, ∀ x y, G.Adj x y →
        f x + 1 = f y ∨ f y + 1 = f x ∨ f x + 4 = f y) →
      (¬ ∃ c₁ c₂ : V → Fin 5,
        (∀ x y, G.Adj x y → c₁ x = 4 ∨ c₁ x ≠ c₁ y) ∧
        (∀ x y, G.Adj x y → c₂ x = 4 ∨ c₂ x ≠ c₂ y) ∧
        (∀ x y, G.Adj x y →
          Erdos23EdgeBlockCover.keeps (c₁ x) (c₁ y) ∨
          Erdos23EdgeBlockCover.keeps (c₂ x) (c₂ y))) →
      (¬ ∃ f : V → Fin 14, ∀ x y, G.Adj x y → Erdos23EdgeBlockCover.adjacent (f x) (f y)) →
      ∃ S : Finset V,
        (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card ≤ n ^ 2

/-! ## Section 3: Re-Exported Subcase & Balanced-Master Declarations -/

-- (b) Independent-set cut bound (`indep_cut_295`) and published-gap homomorphism subcases

/-- Every triangle-free graph on `5n` vertices with an independent set of size at least
    `2.95n` admits a bipartite cut leaving at most `n²` same-side edges. -/
theorem indep_cut_295 {n : ℕ} {V : Type} [Fintype V] (hcard : Fintype.card V = 5 * n)
    (G : SimpleGraph V) (hG : G.CliqueFree 3)
    (I : Finset V) (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) (hsize : 59 * n ≤ 20 * I.card) :
    ∃ S : Finset V,
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card ≤ n ^ 2 :=
  Leaf3Subcases.indep_cut_295 hcard G hG I hI hsize

/-- Bipartite deletion form of `indep_cut_295` on the published Leaf-3 density gap `[3.1075 n², 3.99625 n²]`. -/
theorem erdos23_gap_of_indep_ge_295 (n : ℕ) (V : Type) [Fintype V] (hcard : Fintype.card V = 5 * n)
    (G : SimpleGraph V) (hG : G.CliqueFree 3)
    (hgap : 1243 * n ^ 2 ≤ 400 * G.edgeFinset.card ∧ 800 * G.edgeFinset.card ≤ 3197 * n ^ 2)
    (I : Finset V) (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) (hsize : 59 * n ≤ 20 * I.card) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ n ^ 2 :=
  Leaf3Subcases.erdos23_gap_of_indep_ge_295 n V hcard G hG hgap I hI hsize

/-- Graphs on the published Leaf-3 gap admitting a homomorphism to the Clebsch graph `Cl₁₆` satisfy `β(G) ≤ n²`. -/
theorem erdos23_gap_of_clebsch_hom (n : ℕ) (V : Type) [Fintype V] (hcard : Fintype.card V = 5 * n)
    (G : SimpleGraph V)
    (hgap : 1243 * n ^ 2 ≤ 400 * G.edgeFinset.card ∧ 800 * G.edgeFinset.card ≤ 3197 * n ^ 2)
    (f : V → Fin 16)
    (hf : ∀ x y, G.Adj x y → (f x).val ^^^ (f y).val = 1 ∨ (f x).val ^^^ (f y).val = 2 ∨
      (f x).val ^^^ (f y).val = 4 ∨ (f x).val ^^^ (f y).val = 8 ∨ (f x).val ^^^ (f y).val = 15) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ n ^ 2 :=
  Leaf3Subcases.erdos23_gap_of_clebsch_hom n V hcard G hgap f hf

/-- Graphs on the published Leaf-3 gap admitting a homomorphism to the Petersen graph satisfy `β(G) ≤ n²`. -/
theorem erdos23_gap_of_petersen_hom (n : ℕ) (V : Type) [Fintype V] (hcard : Fintype.card V = 5 * n)
    (G : SimpleGraph V)
    (hgap : 1243 * n ^ 2 ≤ 400 * G.edgeFinset.card ∧ 800 * G.edgeFinset.card ≤ 3197 * n ^ 2)
    (f : V → Fin 10)
    (hf : ∀ x y, G.Adj x y →
      ((f x).val < 5 ∧ (f y).val < 5 ∧ ((f x).val + 1 = (f y).val ∨ (f y).val + 1 = (f x).val ∨
          ((f x).val = 0 ∧ (f y).val = 4) ∨ ((f x).val = 4 ∧ (f y).val = 0))) ∨
       (5 ≤ (f x).val ∧ 5 ≤ (f y).val ∧
          (((f x).val - 5 + 2) % 5 = (f y).val - 5 ∨ ((f y).val - 5 + 2) % 5 = (f x).val - 5)) ∨
       ((f x).val + 5 = (f y).val ∨ (f y).val + 5 = (f x).val)) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ n ^ 2 :=
  Leaf3Subcases.erdos23_gap_of_petersen_hom n V hcard G hgap f hf

/-- Graphs on the published Leaf-3 gap admitting a homomorphism to the Grötzsch graph satisfy `β(G) ≤ n²`. -/
theorem erdos23_gap_of_grotzsch_hom (n : ℕ) (V : Type) [Fintype V] (hcard : Fintype.card V = 5 * n)
    (G : SimpleGraph V)
    (hgap : 1243 * n ^ 2 ≤ 400 * G.edgeFinset.card ∧ 800 * G.edgeFinset.card ≤ 3197 * n ^ 2)
    (f : V → Fin 11)
    (hf : ∀ x y, G.Adj x y →
      (((f x).val < 5 ∧ (f y).val < 5 ∧ (((f x).val + 1) % 5 = (f y).val ∨ ((f y).val + 1) % 5 = (f x).val)) ∨
       ((f x).val < 5 ∧ 5 ≤ (f y).val ∧ (f y).val < 10 ∧
          (((f x).val + 1) % 5 = (f y).val - 5 ∨ ((f y).val - 5 + 1) % 5 = (f x).val)) ∨
       ((f y).val < 5 ∧ 5 ≤ (f x).val ∧ (f x).val < 10 ∧
          (((f y).val + 1) % 5 = (f x).val - 5 ∨ ((f x).val - 5 + 1) % 5 = (f y).val)) ∨
       ((f x).val = 10 ∧ 5 ≤ (f y).val ∧ (f y).val < 10) ∨
       ((f y).val = 10 ∧ 5 ≤ (f x).val ∧ (f x).val < 10))) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ n ^ 2 :=
  Leaf3Subcases.erdos23_gap_of_grotzsch_hom n V hcard G hgap f hf

/-- Graphs on the published Leaf-3 gap admitting a homomorphism to the Wagner graph `M₈` satisfy `β(G) ≤ n²`. -/
theorem erdos23_gap_of_wagner_hom (n : ℕ) (V : Type) [Fintype V] (hcard : Fintype.card V = 5 * n)
    (G : SimpleGraph V)
    (hgap : 1243 * n ^ 2 ≤ 400 * G.edgeFinset.card ∧ 800 * G.edgeFinset.card ≤ 3197 * n ^ 2)
    (f : V → Fin 8) (hf : ∀ x y, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x ∨ f x + 4 = f y) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ n ^ 2 :=
  Leaf3Subcases.erdos23_gap_of_wagner_hom n V hcard G hgap f hf

-- (c) Conditional block-cover and `r4`-template exclusions

/-- Two pairs of disjoint induced bipartite blocks covering all edges force `e ≥ 4n² + 4`
    under the Leaf-3 disjoint-bipartite hypothesis. -/
theorem density_of_block_cover {V : Type} [Fintype V] (G : SimpleGraph V) (n : ℕ)
    (c₁ c₂ : V → Fin 5)
    (hp₁ : ∀ x y, G.Adj x y → c₁ x = 4 ∨ c₁ x ≠ c₁ y)
    (hp₂ : ∀ x y, G.Adj x y → c₂ x = 4 ∨ c₂ x ≠ c₂ y)
    (cover : ∀ x y, G.Adj x y →
      Erdos23EdgeBlockCover.keeps (c₁ x) (c₁ y) ∨
      Erdos23EdgeBlockCover.keeps (c₂ x) (c₂ y))
    (hblocks : Erdos23EdgeBlockCover.disjointBipartiteBound G n) :
    4 * n ^ 2 + 4 ≤ G.edgeFinset.card :=
  Erdos23EdgeBlockCover.density_of_block_cover G n c₁ c₂ hp₁ hp₂ cover hblocks

/-- A homomorphism into the 14-vertex `r4` template forces `e ≥ 4n² + 4`
    under the Leaf-3 disjoint-bipartite hypothesis. -/
theorem density_of_r4_template {V : Type} [Fintype V] (G : SimpleGraph V) (n : ℕ)
    (f : V → Fin 14) (hf : ∀ x y, G.Adj x y → Erdos23EdgeBlockCover.adjacent (f x) (f y))
    (hblocks : Erdos23EdgeBlockCover.disjointBipartiteBound G n) :
    4 * n ^ 2 + 4 ≤ G.edgeFinset.card :=
  Erdos23EdgeBlockCover.density_of_r4_template G n f hf hblocks

/-- Direct Leaf-3 exclusion of any two-pair disjoint bipartite block cover (`e < 4n²` contradicts `4n² + 4 ≤ e`). -/
theorem leaf3_no_block_cover {V : Type} [Fintype V] (G : SimpleGraph V) (n : ℕ)
    (hhi : G.edgeFinset.card < 4 * n ^ 2)
    (hblocks : Erdos23EdgeBlockCover.disjointBipartiteBound G n)
    (c₁ c₂ : V → Fin 5)
    (hp₁ : ∀ x y, G.Adj x y → c₁ x = 4 ∨ c₁ x ≠ c₁ y)
    (hp₂ : ∀ x y, G.Adj x y → c₂ x = 4 ∨ c₂ x ≠ c₂ y)
    (cover : ∀ x y, G.Adj x y →
      Erdos23EdgeBlockCover.keeps (c₁ x) (c₁ y) ∨
      Erdos23EdgeBlockCover.keeps (c₂ x) (c₂ y)) :
    False := by
  have hge := density_of_block_cover G n c₁ c₂ hp₁ hp₂ cover hblocks
  omega

/-- Direct Leaf-3 exclusion of the 14-vertex `r4` template (`e < 4n²` contradicts `4n² + 4 ≤ e`). -/
theorem leaf3_no_r4_template {V : Type} [Fintype V] (G : SimpleGraph V) (n : ℕ)
    (hhi : G.edgeFinset.card < 4 * n ^ 2)
    (hblocks : Erdos23EdgeBlockCover.disjointBipartiteBound G n)
    (f : V → Fin 14) (hf : ∀ x y, G.Adj x y → Erdos23EdgeBlockCover.adjacent (f x) (f y)) :
    False := by
  have hge := density_of_r4_template G n f hf hblocks
  omega

-- (d) Balanced 3-colorable Leaf-3 master theorems

/-- Every balanced 3-colorable Leaf-3 graph without an `≤ n²` bipartite cut satisfies all
    13 conjuncts of `BalancedLeaf3OpenResidual`. -/
theorem balanced_3col_leaf3_counterexample_in_residual
    (n m : ℕ) (V : Type) [Fintype V] (hcard : Fintype.card V = 5 * n)
    (G : SimpleGraph V) (hG : G.CliqueFree 3)
    (hlo : 3 * n ^ 2 + 2 < G.edgeFinset.card)
    (hdisj : ∀ W1 W2 : Finset V, Disjoint W1 W2 → ∀ b1 b2 : V → Bool,
      (∀ x ∈ W1, ∀ y ∈ W1, G.Adj x y → b1 x ≠ b1 y) →
      (∀ x ∈ W2, ∀ y ∈ W2, G.Adj x y → b2 x ≠ b2 y) →
      2 * n ^ 2 + 1 + (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ W1)).card +
        (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ W2)).card < G.edgeFinset.card)
    (col : V → Fin 3) (hcol : ∀ x y, G.Adj x y → col x ≠ col y)
    (hsz : ∀ i : Fin 3, ((Finset.univ : Finset V).filter (fun v => col v = i)).card = m)
    (hnocut : ¬ ∃ S : Finset V,
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card ≤ n ^ 2) :
    BalancedLeaf3OpenResidual G n m col :=
  Erdos23ThreeColBalancedMaster.balanced_3col_leaf3_counterexample_in_residual
    n m V hcard G hG hlo hdisj col hcol hsz hnocut

/-- Balanced 3-colorable Leaf-3 `H1` reduction: outside `BalancedLeaf3OpenResidual`,
    every balanced 3-colorable Leaf-3 graph has a partition with `≤ n²` same-side edges. -/
theorem balanced_3col_leaf3_H1_reduction
    (n m : ℕ) (V : Type) [Fintype V] (hcard : Fintype.card V = 5 * n)
    (G : SimpleGraph V) (hG : G.CliqueFree 3)
    (hmax : ∀ L : SimpleGraph V, G ≤ L → L.CliqueFree 3 → L = G)
    (hlo : 3 * n ^ 2 + 2 < G.edgeFinset.card) (hhi : G.edgeFinset.card < 4 * n ^ 2)
    (hI : ∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) → I.card < 3 * n)
    (hmin : ∃ v : V, 8 * G.degree v ≤ 15 * n)
    (hdiam : ∀ u v : V, u ≠ v → ¬ G.Adj u v → ∃ w : V, G.Adj u w ∧ G.Adj v w)
    (hnbr : ∀ v : V, n ^ 2 + ∑ u ∈ G.neighborFinset v, G.degree u < G.edgeFinset.card)
    (hadj : ∀ u v : V, G.Adj u v →
      5 * n ^ 2 + 5 + ∑ a ∈ G.neighborFinset u, G.degree a +
        ∑ b ∈ G.neighborFinset v, G.degree b ≤ 3 * G.edgeFinset.card)
    (hdisj : ∀ W1 W2 : Finset V, Disjoint W1 W2 → ∀ b1 b2 : V → Bool,
      (∀ x ∈ W1, ∀ y ∈ W1, G.Adj x y → b1 x ≠ b1 y) →
      (∀ x ∈ W2, ∀ y ∈ W2, G.Adj x y → b2 x ≠ b2 y) →
      2 * n ^ 2 + 1 + (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ W1)).card +
        (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ W2)).card < G.edgeFinset.card)
    (hC5 : ∃ a b c d e : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a)
    (hmap : ¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x)
    (col : V → Fin 3) (hcol : ∀ x y, G.Adj x y → col x ≠ col y)
    (hsz : ∀ i : Fin 3, ((Finset.univ : Finset V).filter (fun v => col v = i)).card = m)
    (hout : ¬ BalancedLeaf3OpenResidual G n m col) :
    ∃ S : Finset V,
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card ≤ n ^ 2 :=
  Erdos23ThreeColBalancedMaster.balanced_3col_leaf3_H1_reduction
    n m V hcard G hG hmax hlo hhi hI hmin hdiam hnbr hadj hdisj hC5 hmap col hcol hsz hout

/-- Bridge converting any proof of `BalancedLeaf3NoResidual` directly into the
    balanced 3-colorable case of `Leaf3`. -/
theorem leaf3_H1_of_balanced_3col_and_no_residual
    (hnores : BalancedLeaf3NoResidual) :
    ∀ (n m : ℕ) (V : Type) [Fintype V], Fintype.card V = 5 * n →
      ∀ (G : SimpleGraph V), G.CliqueFree 3 →
      (∀ L : SimpleGraph V, G ≤ L → L.CliqueFree 3 → L = G) →
      3 * n ^ 2 + 2 < G.edgeFinset.card → G.edgeFinset.card < 4 * n ^ 2 →
      (∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) → I.card < 3 * n) →
      (∃ v : V, 8 * G.degree v ≤ 15 * n) →
      (∀ u v : V, u ≠ v → ¬ G.Adj u v → ∃ w : V, G.Adj u w ∧ G.Adj v w) →
      (∀ v : V, n ^ 2 + ∑ u ∈ G.neighborFinset v, G.degree u < G.edgeFinset.card) →
      (∀ u v : V, G.Adj u v →
        5 * n ^ 2 + 5 + ∑ a ∈ G.neighborFinset u, G.degree a +
          ∑ b ∈ G.neighborFinset v, G.degree b ≤ 3 * G.edgeFinset.card) →
      (∀ W1 W2 : Finset V, Disjoint W1 W2 → ∀ b1 b2 : V → Bool,
        (∀ x ∈ W1, ∀ y ∈ W1, G.Adj x y → b1 x ≠ b1 y) →
        (∀ x ∈ W2, ∀ y ∈ W2, G.Adj x y → b2 x ≠ b2 y) →
        2 * n ^ 2 + 1 + (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ W1)).card +
          (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ W2)).card < G.edgeFinset.card) →
      (∃ a b c d e : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a) →
      (¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x) →
      ∀ (col : V → Fin 3), (∀ x y, G.Adj x y → col x ≠ col y) →
      (∀ i : Fin 3, ((Finset.univ : Finset V).filter (fun v => col v = i)).card = m) →
      ∃ S : Finset V,
        (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card ≤ n ^ 2 :=
  Erdos23ThreeColBalancedMaster.leaf3_H1_of_balanced_3col_and_no_residual hnores

/-- Under the hypothesis that every Leaf-3 graph admits a balanced 3-coloring,
    `BalancedLeaf3NoResidual` closes `Leaf3` completely. -/
theorem leaf3_of_balanced_3col_assumption
    (hnores : BalancedLeaf3NoResidual)
    (h3col : ∀ (n : ℕ) (V : Type) [Fintype V], Fintype.card V = 5 * n →
      ∀ (G : SimpleGraph V), G.CliqueFree 3 →
      (∀ L : SimpleGraph V, G ≤ L → L.CliqueFree 3 → L = G) →
      3 * n ^ 2 + 2 < G.edgeFinset.card → G.edgeFinset.card < 4 * n ^ 2 →
      (∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) → I.card < 3 * n) →
      (∃ v : V, 8 * G.degree v ≤ 15 * n) →
      (∀ u v : V, u ≠ v → ¬ G.Adj u v → ∃ w : V, G.Adj u w ∧ G.Adj v w) →
      (∀ v : V, n ^ 2 + ∑ u ∈ G.neighborFinset v, G.degree u < G.edgeFinset.card) →
      (∀ u v : V, G.Adj u v →
        5 * n ^ 2 + 5 + ∑ a ∈ G.neighborFinset u, G.degree a +
          ∑ b ∈ G.neighborFinset v, G.degree b ≤ 3 * G.edgeFinset.card) →
      (∀ W1 W2 : Finset V, Disjoint W1 W2 → ∀ b1 b2 : V → Bool,
        (∀ x ∈ W1, ∀ y ∈ W1, G.Adj x y → b1 x ≠ b1 y) →
        (∀ x ∈ W2, ∀ y ∈ W2, G.Adj x y → b2 x ≠ b2 y) →
        2 * n ^ 2 + 1 + (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ W1)).card +
          (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ W2)).card < G.edgeFinset.card) →
      (∃ a b c d e : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a) →
      (¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x) →
      ∃ (m : ℕ) (col : V → Fin 3), (∀ x y, G.Adj x y → col x ≠ col y) ∧
        (∀ i : Fin 3, ((Finset.univ : Finset V).filter (fun v => col v = i)).card = m)) :
    Leaf3 := by
  intro n V _ hcard G hG hmax hlo hhi hI hmin hdiam hnbr hadj hdisj hC5 hmap
  obtain ⟨m, col, hcol, hsz⟩ :=
    h3col n V hcard G hG hmax hlo hhi hI hmin hdiam hnbr hadj hdisj hC5 hmap
  exact leaf3_H1_of_balanced_3col_and_no_residual hnores
    n m V hcard G hG hmax hlo hhi hI hmin hdiam hnbr hadj hdisj hC5 hmap col hcol hsz

/-! ## Section 4: Complete End-to-End Four-Leaf & Balanced-Residual Compositions -/

/-- Complete four-leaf reduction theorem tying `Erdos23.Statements.general`
    directly to `Leaf1`, `Leaf2`, `Leaf3`, and `Leaf4`. -/
theorem erdos23_of_four_leaves :
    Leaf1 → Leaf2 → Leaf3 → Leaf4 → Erdos23.Statements.general :=
  fun h1 h2 h3 h4 =>
    OMA.R_Erdos23_erdos_23_R2.main
      (OMA.R_Erdos23_erdos_23_R2_H1_R1.main
        (OMA.R_Erdos23_erdos_23_R2_H1_R1_H1_R1.main
          (OMA.R_Erdos23_erdos_23_R2_H1_R1_H1_R1_H1_R1.main h1 h2)
          (OMA.R_Erdos23_erdos_23_R2_H1_R1_H1_R1_H2_R1.main h3 h4))
        HalfCut.sol_r2_h1_r1)
      HalfCut.sol_r2

/-- Splits `Leaf3` at whether a balanced 3-coloring exists, wiring the balanced case
    directly to `BalancedLeaf3NoResidual`. -/
theorem leaf3_of_non_balanced_and_no_residual :
    Leaf3NonBalanced3Col → BalancedLeaf3NoResidual → Leaf3 := by
  intro hnonbal hnores n V _ hcard G hG hmax hlo hhi hI hmin hdiam hnbr hadj hdisj hC5 hmap
  by_cases hbal : ∃ (m : ℕ) (col : V → Fin 3),
      (∀ x y, G.Adj x y → col x ≠ col y) ∧
      (∀ i : Fin 3, ((Finset.univ : Finset V).filter (fun v => col v = i)).card = m)
  · obtain ⟨m, col, hcol, hsz⟩ := hbal
    exact balanced_3col_leaf3_H1_reduction
      n m V hcard G hG hmax hlo hhi hI hmin hdiam hnbr hadj hdisj hC5 hmap col hcol hsz
      (hnores n m V hcard G hG hmax hlo hhi hI hmin hdiam hnbr hadj hdisj hC5 hmap col hcol hsz)
  · exact hnonbal n V hcard G hG hmax hlo hhi hI hmin hdiam hnbr hadj hdisj hC5 hmap hbal

/-- Full end-to-end theorem composing `Erdos23.Statements.general` with `Leaf1`,
    `Leaf2`, `Leaf3NonBalanced3Col`, the exact 13-conjunct open balanced residual
    (`BalancedLeaf3NoResidual`), and `Leaf4`. -/
theorem erdos23_of_four_leaves_and_balanced_residual :
    Leaf1 → Leaf2 → Leaf3NonBalanced3Col → BalancedLeaf3NoResidual → Leaf4 →
      Erdos23.Statements.general :=
  fun h1 h2 hnonbal hnores h4 =>
    erdos23_of_four_leaves h1 h2
      (leaf3_of_non_balanced_and_no_residual hnonbal hnores) h4

/-- Sharpened end-to-end reduction integrating the four-leaf tree, the balanced
    3-color residual (`BalancedLeaf3OpenResidual`), and all formally verified Leaf-3
    exclusions (`indep_cut_295`, `clebsch_cut`, `wagner_a3_cut`,
    `density_of_block_cover`, `density_of_r4_template`). -/
theorem erdos23_of_four_leaves_sharpened :
    Leaf1 → Leaf2 → Leaf3NonBalanced3ColSharpened → BalancedLeaf3NoResidual → Leaf4 →
      Erdos23.Statements.general := by
  intro h1 h2 hnonbal_sharp hnores h4
  refine erdos23_of_four_leaves h1 h2 ?_ h4
  intro n V _ hcard G hG hmax hlo hhi hI hmin hdiam hnbr hadj hdisj hC5 hmap
  by_cases hbal : ∃ (m : ℕ) (col : V → Fin 3),
      (∀ x y, G.Adj x y → col x ≠ col y) ∧
      (∀ i : Fin 3, ((Finset.univ : Finset V).filter (fun v => col v = i)).card = m)
  · obtain ⟨m, col, hcol, hsz⟩ := hbal
    exact balanced_3col_leaf3_H1_reduction
      n m V hcard G hG hmax hlo hhi hI hmin hdiam hnbr hadj hdisj hC5 hmap col hcol hsz
      (hnores n m V hcard G hG hmax hlo hhi hI hmin hdiam hnbr hadj hdisj hC5 hmap col hcol hsz)
  · by_cases hIbig : ∃ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) ∧ 59 * n ≤ 20 * I.card
    · obtain ⟨I, hIind, hsize⟩ := hIbig
      exact indep_cut_295 hcard G hG I hIind hsize
    · have hI295 : ∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) → 20 * I.card < 59 * n := by
        intro I hIind
        by_contra hle
        exact hIbig ⟨I, hIind, not_lt.1 hle⟩
      by_cases hclebsch : ∃ f : V → Fin 16, ∀ x y, G.Adj x y →
          (f x).val ^^^ (f y).val = 1 ∨ (f x).val ^^^ (f y).val = 2 ∨
          (f x).val ^^^ (f y).val = 4 ∨ (f x).val ^^^ (f y).val = 8 ∨
          (f x).val ^^^ (f y).val = 15
      · obtain ⟨f, hf⟩ := hclebsch
        exact Leaf3Subcases.clebsch_cut (n := n) G (by omega) f hf
      · by_cases hwagner : ∃ f : V → Fin 8, ∀ x y, G.Adj x y →
            f x + 1 = f y ∨ f y + 1 = f x ∨ f x + 4 = f y
        · obtain ⟨f, hf⟩ := hwagner
          exact Leaf3Subcases.wagner_a3_cut (n := n) G (by omega) f hf
        · have hnoblock : ¬ ∃ c₁ c₂ : V → Fin 5,
              (∀ x y, G.Adj x y → c₁ x = 4 ∨ c₁ x ≠ c₁ y) ∧
              (∀ x y, G.Adj x y → c₂ x = 4 ∨ c₂ x ≠ c₂ y) ∧
              (∀ x y, G.Adj x y →
                Erdos23EdgeBlockCover.keeps (c₁ x) (c₁ y) ∨
                Erdos23EdgeBlockCover.keeps (c₂ x) (c₂ y)) := by
            rintro ⟨c₁, c₂, hp₁, hp₂, hcov⟩
            exact leaf3_no_block_cover G n hhi hdisj c₁ c₂ hp₁ hp₂ hcov
          have hnor4 : ¬ ∃ f : V → Fin 14, ∀ x y, G.Adj x y →
              Erdos23EdgeBlockCover.adjacent (f x) (f y) := by
            rintro ⟨f, hf⟩
            exact leaf3_no_r4_template G n hhi hdisj f hf
          exact hnonbal_sharp n V hcard G hG hmax hlo hhi hI hmin hdiam hnbr hadj hdisj
            hC5 hmap hbal hI295 hclebsch hwagner hnoblock hnor4

end

end Erdos23.Interface

/-! ## Section 5: Complete TCB-0 Axiom Audit of Every Exported Headline Theorem -/

#print axioms Erdos23.Interface.HalfCut.sol_r2
#print axioms Erdos23.Interface.HalfCut.sol_r2_h1_r1
#print axioms Erdos23.Interface.erdos23_of_four_leaves
#print axioms Erdos23.Interface.leaf3_of_non_balanced_and_no_residual
#print axioms Erdos23.Interface.erdos23_of_four_leaves_and_balanced_residual
#print axioms Erdos23.Interface.erdos23_of_four_leaves_sharpened
#print axioms Erdos23.Interface.indep_cut_295
#print axioms Erdos23.Interface.erdos23_gap_of_indep_ge_295
#print axioms Erdos23.Interface.erdos23_gap_of_clebsch_hom
#print axioms Erdos23.Interface.erdos23_gap_of_petersen_hom
#print axioms Erdos23.Interface.erdos23_gap_of_grotzsch_hom
#print axioms Erdos23.Interface.erdos23_gap_of_wagner_hom
#print axioms Erdos23.Interface.density_of_block_cover
#print axioms Erdos23.Interface.density_of_r4_template
#print axioms Erdos23.Interface.leaf3_no_block_cover
#print axioms Erdos23.Interface.leaf3_no_r4_template
#print axioms Erdos23.Interface.balanced_3col_leaf3_counterexample_in_residual
#print axioms Erdos23.Interface.balanced_3col_leaf3_H1_reduction
#print axioms Erdos23.Interface.leaf3_H1_of_balanced_3col_and_no_residual
#print axioms Erdos23.Interface.leaf3_of_balanced_3col_assumption
