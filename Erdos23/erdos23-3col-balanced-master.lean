import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Master formalization for the balanced (equal-class) 3-colorable case of Leaf 3
(`OMA.R_Erdos23_erdos_23_R2_H1_R1_H1_R1_H2_R1.H1`; exact `H1` signature compatibility
is checked separately in `scratch/erdos23-3col-h1-compat.lean`), assembling:
1. `Erdos23ThreeColLowImb`: zero-imbalance closure and positive-imbalance certificates `Cert1..3`.
2. `Erdos23ThreeColOptHalfNS`: `3choice` L1, fixed-class cuts, `OptHalfNS` exact sum identity and Jensen bound,
   stronger `I + J` cap, `OptSingleNbhd + ReassignC`, `ThreshBlk + ReassignC`, and
   `same_col_nonedge_ns_two_cut_eq`.
3. `Erdos23ThreeColSD`: same-color SD moment with greedy attachments, its `hdisj` cap,
   and the same-anchor pair-cut consequence of exceeding that cap.
4. `Erdos23ThreeColBalancedMaster`: unified bridges to exact Leaf 3 `H1` hypotheses/conclusion
   and the shrunken open residual `BalancedLeaf3OpenResidual`.
-/


namespace Erdos23ThreeColLowImb
section

open SimpleGraph Finset

lemma fin3_distinct : ∀ i : Fin 3, i ≠ i + 1 ∧ i ≠ i + 2 ∧ i + 1 ≠ i + 2 := by decide +kernel
lemma fin3_exhaust : ∀ i x : Fin 3, x = i ∨ x = i + 1 ∨ x = i + 2 := by decide +kernel
lemma fin3_step : ∀ i : Fin 3,
    i + 1 + 1 = i + 2 ∧ i + 2 + 1 = i ∧ i + 1 + 2 = i ∧ i + 2 + 2 = i + 1 := by decide +kernel
lemma univ_fin3 : (univ : Finset (Fin 3)) = {0, 1, 2} := by decide +kernel

lemma sum_fin3 {M : Type*} [AddCommMonoid M] (f : Fin 3 → M) :
    ∑ i : Fin 3, f i = f 0 + f 1 + f 2 := by
  rw [univ_fin3, Finset.sum_insert (by decide +kernel), Finset.sum_insert (by decide +kernel),
      Finset.sum_singleton, add_assoc]

section
open scoped Classical

/-! ## Section 1: Core cut, neighborhood-split, and per-class D_sym bound -/

lemma same_mk {V : Type*} (S : Finset V) (u v : V) :
    (∀ x ∈ s(u, v), ∀ y ∈ s(u, v), (x ∈ S ↔ y ∈ S)) ↔ (u ∈ S ↔ v ∈ S) := by
  simp only [Sym2.mem_iff]
  constructor
  · intro h; exact h u (Or.inl rfl) v (Or.inr rfl)
  · rintro h x (rfl | rfl) y (rfl | rfl) <;> tauto

lemma cut_graph {V : Type} [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧
      (G.edgeFinset \ H.edgeFinset).card =
        (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card := by
  let H : SimpleGraph V :=
    { Adj := fun u v => G.Adj u v ∧ ¬ (u ∈ S ↔ v ∈ S)
      symm := ⟨fun _ _ h => ⟨h.1.symm, fun h' => h.2 h'.symm⟩⟩
      loopless := ⟨fun _ h => h.2 Iff.rfl⟩ }
  have hH : ∀ u v, H.Adj u v ↔ (G.Adj u v ∧ ¬ (u ∈ S ↔ v ∈ S)) := fun _ _ => Iff.rfl
  refine ⟨H, fun u v h => ((hH u v).1 h).1, ?_, ?_⟩
  · refine ⟨Coloring.mk (fun v => if v ∈ S then (0 : Fin 2) else 1) ?_⟩
    intro u v huv
    have hc := ((hH u v).1 huv).2
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv] at hc ⊢
  · congr 1
    ext e
    induction e using Sym2.ind with | _ u v =>
    simp only [Finset.mem_sdiff, Finset.mem_filter, mem_edgeFinset, mem_edgeSet, same_mk, hH]
    tauto

lemma tri {V : Type} {G : SimpleGraph V} (hG : G.CliqueFree 3) {a b c : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) : False := by
  have hne_ab : a ≠ b := hab.ne
  have hne_ac : a ≠ c := hac.ne
  have hne_bc : b ≠ c := hbc.ne
  have hcl : G.IsClique ({a, b, c} : Finset V) := by
    simp only [isClique_iff, Set.Pairwise, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) hne
    · exact absurd rfl hne
    · exact hab
    · exact hac
    · exact hab.symm
    · exact absurd rfl hne
    · exact hbc
    · exact hac.symm
    · exact hbc.symm
    · exact absurd rfl hne
  have hcard : ({a, b, c} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hne_bc]
    · simp [hne_ab, hne_ac]
  exact hG ({a, b, c} : Finset V) ⟨hcl, hcard⟩

noncomputable def Lset {V : Type} [Fintype V] (G : SimpleGraph V) (A B : Finset V) (v : V) : Finset V :=
  (A ∪ B).filter (G.Adj v)

noncomputable def Rset {V : Type} [Fintype V] (G : SimpleGraph V) (A B : Finset V) (v : V) : Finset V :=
  (A ∪ B) \ Lset G A B v

noncomputable def p1Val {V : Type} [Fintype V] (G : SimpleGraph V) (A B : Finset V) (v : V) : ℕ :=
  (((A \ Lset G A B v) ×ˢ (B \ Lset G A B v)).filter (fun p => G.Adj p.1 p.2)).card

noncomputable def cCodeg {V : Type} [Fintype V] (G : SimpleGraph V) (A B : Finset V) (v z : V) : ℕ :=
  ((Lset G A B v).filter (G.Adj z)).card

noncomputable def dAB {V : Type} [Fintype V] (G : SimpleGraph V) (A B : Finset V) (z : V) : ℕ :=
  ((A ∪ B).filter (G.Adj z)).card

noncomputable def p2Val {V : Type} [Fintype V] (G : SimpleGraph V) (A B C : Finset V) (v : V) : ℕ :=
  ∑ z ∈ C, min (cCodeg G A B v z) (dAB G A B z - cCodeg G A B v z)

noncomputable def nsVal {V : Type} [Fintype V] (G : SimpleGraph V) (A B C : Finset V) (v : V) : ℕ :=
  p1Val G A B v + p2Val G A B C v

noncomputable def cPart {V : Type} [Fintype V] (G : SimpleGraph V) (X : Finset V) (v z : V) : ℕ :=
  (X.filter (fun x => G.Adj v x ∧ G.Adj z x)).card

noncomputable def dPart {V : Type} [Fintype V] (G : SimpleGraph V) (X : Finset V) (z : V) : ℕ :=
  (X.filter (G.Adj z)).card

noncomputable def eABVal {V : Type} [Fintype V] (G : SimpleGraph V) (A B : Finset V) : ℕ :=
  ((A ×ˢ B).filter (fun p => G.Adj p.1 p.2)).card

lemma card_filter_edges_eq_eAB {V : Type} [Fintype V] (G : SimpleGraph V) (P Q : Finset V)
    (hPQ : Disjoint P Q) :
    (G.edgeFinset.filter (fun e => ∃ a ∈ P, ∃ b ∈ Q, e = s(a, b))).card = eABVal G P Q := by
  unfold eABVal
  symm
  refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    refine Finset.mem_filter.2 ⟨mem_edgeFinset.2 hp.2, p.1, hp.1.1, p.2, hp.1.2, rfl⟩
  · intro p1 hp1 p2 hp2 h
    simp only [Finset.mem_filter, Finset.mem_product] at hp1 hp2
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exfalso
      have ha : p1.1 ∈ P := hp1.1.1
      have hb : p2.2 ∈ Q := hp2.1.2
      rw [h1] at ha
      exact Finset.disjoint_left.1 hPQ ha hb
  · intro e he
    simp only [Finset.mem_filter, mem_edgeFinset] at he
    rcases he.2 with ⟨a, ha, b, hb, rfl⟩
    refine ⟨(a, b), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ha, hb⟩, he.1⟩, rfl⟩

lemma edgeFinset_card_three_part {V : Type} [Fintype V] (G : SimpleGraph V) (A B C : Finset V)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (huniv : A ∪ B ∪ C = univ)
    (hAi : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (hBi : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y)
    (hCi : ∀ x ∈ C, ∀ y ∈ C, ¬ G.Adj x y) :
    G.edgeFinset.card = eABVal G A B + eABVal G B C + eABVal G C A := by
  rw [← card_filter_edges_eq_eAB G A B hAB,
      ← card_filter_edges_eq_eAB G B C hBC,
      ← card_filter_edges_eq_eAB G C A hAC.symm]
  set E_AB := G.edgeFinset.filter (fun e => ∃ a ∈ A, ∃ b ∈ B, e = s(a, b))
  set E_BC := G.edgeFinset.filter (fun e => ∃ b ∈ B, ∃ c ∈ C, e = s(b, c))
  set E_CA := G.edgeFinset.filter (fun e => ∃ c ∈ C, ∃ a ∈ A, e = s(c, a))
  have h12 : Disjoint E_AB E_BC := by
    rw [Finset.disjoint_left]
    rintro e he1 he2
    rcases (Finset.mem_filter.1 he1).2 with ⟨a, ha, b, hb, rfl⟩
    rcases (Finset.mem_filter.1 he2).2 with ⟨b', hb', c', hc', h⟩
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [h1] at ha; exact Finset.disjoint_left.1 hAB ha hb'
    · rw [h1] at ha; exact Finset.disjoint_left.1 hAC ha hc'
  have h13 : Disjoint E_AB E_CA := by
    rw [Finset.disjoint_left]
    rintro e he1 he2
    rcases (Finset.mem_filter.1 he1).2 with ⟨a, ha, b, hb, rfl⟩
    rcases (Finset.mem_filter.1 he2).2 with ⟨c', hc', a', ha', h⟩
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
    · rw [h1] at ha; exact Finset.disjoint_left.1 hAC ha hc'
    · rw [h2] at hb; exact Finset.disjoint_left.1 hBC hb hc'
  have h23 : Disjoint E_BC E_CA := by
    rw [Finset.disjoint_left]
    rintro e he1 he2
    rcases (Finset.mem_filter.1 he1).2 with ⟨b, hb, c, hc, rfl⟩
    rcases (Finset.mem_filter.1 he2).2 with ⟨c', hc', a', ha', h⟩
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [h1] at hb; exact Finset.disjoint_left.1 hBC hb hc'
    · rw [h1] at hb; exact Finset.disjoint_left.1 hAB ha' hb
  have hunion : G.edgeFinset = E_AB ∪ E_BC ∪ E_CA := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    simp only [E_AB, E_BC, E_CA, Finset.mem_union, Finset.mem_filter, mem_edgeFinset]
    constructor
    · intro huv
      have hu : u ∈ A ∪ B ∪ C := by rw [huniv]; exact Finset.mem_univ u
      have hv : v ∈ A ∪ B ∪ C := by rw [huniv]; exact Finset.mem_univ v
      simp only [Finset.mem_union] at hu hv
      rcases hu with (hu | hu) | hu <;> rcases hv with (hv | hv) | hv
      · exact absurd huv (hAi u hu v hv)
      · left; left; exact ⟨huv, u, hu, v, hv, rfl⟩
      · right; exact ⟨huv, v, hv, u, hu, Sym2.eq_swap⟩
      · left; left; exact ⟨huv, v, hv, u, hu, Sym2.eq_swap⟩
      · exact absurd huv (hBi u hu v hv)
      · left; right; exact ⟨huv, u, hu, v, hv, rfl⟩
      · right; exact ⟨huv, u, hu, v, hv, rfl⟩
      · left; right; exact ⟨huv, v, hv, u, hu, Sym2.eq_swap⟩
      · exact absurd huv (hCi u hu v hv)
    · rintro ((⟨huv, _⟩ | ⟨huv, _⟩) | ⟨huv, _⟩) <;> exact huv
  rw [hunion, Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨h13, h23⟩),
      Finset.card_union_of_disjoint h12]

lemma cut_two_part_eq_eAB {V : Type} [Fintype V] (G : SimpleGraph V) (A B C : Finset V)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (huniv : A ∪ B ∪ C = univ)
    (hAi : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (hBi : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y)
    (hCi : ∀ x ∈ C, ∀ y ∈ C, ¬ G.Adj x y) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧
      (G.edgeFinset \ H.edgeFinset).card = eABVal G B C := by
  obtain ⟨H, hle, hbip, hcard⟩ := cut_graph G A
  refine ⟨H, hle, hbip, ?_⟩
  rw [hcard, ← card_filter_edges_eq_eAB G B C hBC]
  congr 1
  ext e
  induction e using Sym2.ind with | _ u v =>
  simp only [Finset.mem_filter, mem_edgeFinset, same_mk]
  constructor
  · rintro ⟨huv, hiff⟩
    refine ⟨huv, ?_⟩
    have hu : u ∈ A ∪ B ∪ C := by rw [huniv]; exact Finset.mem_univ u
    have hv : v ∈ A ∪ B ∪ C := by rw [huniv]; exact Finset.mem_univ v
    simp only [Finset.mem_union] at hu hv
    rcases hu with (hu | hu) | hu <;> rcases hv with (hv | hv) | hv
    · exact absurd huv (hAi u hu v hv)
    · exfalso; exact Finset.disjoint_left.1 hAB (hiff.1 hu) hv
    · exfalso; exact Finset.disjoint_left.1 hAC (hiff.1 hu) hv
    · exfalso; exact Finset.disjoint_left.1 hAB (hiff.2 hv) hu
    · exact absurd huv (hBi u hu v hv)
    · exact ⟨u, hu, v, hv, rfl⟩
    · exfalso; exact Finset.disjoint_left.1 hAC (hiff.2 hv) hu
    · exact ⟨v, hv, u, hu, Sym2.eq_swap⟩
    · exact absurd huv (hCi u hu v hv)
  · rintro ⟨huv, b, hb, c, hc, h⟩
    refine ⟨huv, ?_⟩
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hu' : u ∉ A := by rw [h1]; exact fun h => Finset.disjoint_left.1 hAB h hb
      have hv' : v ∉ A := by rw [h2]; exact fun h => Finset.disjoint_left.1 hAC h hc
      tauto
    · have hu' : u ∉ A := by rw [h1]; exact fun h => Finset.disjoint_left.1 hAC h hc
      have hv' : v ∉ A := by rw [h2]; exact fun h => Finset.disjoint_left.1 hAB h hb
      tauto

theorem three_choice_bipartite_le {V : Type} [Fintype V] (G : SimpleGraph V) (A B C : Finset V)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (huniv : A ∪ B ∪ C = univ)
    (hAi : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (hBi : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y)
    (hCi : ∀ x ∈ C, ∀ y ∈ C, ¬ G.Adj x y) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧
      3 * (G.edgeFinset \ H.edgeFinset).card ≤ G.edgeFinset.card := by
  have hE := edgeFinset_card_three_part G A B C hAB hAC hBC huniv hAi hBi hCi
  obtain ⟨H1, hle1, hbip1, hc1⟩ := cut_two_part_eq_eAB G A B C hAB hAC hBC huniv hAi hBi hCi
  have huniv2 : B ∪ C ∪ A = univ := by ext x; simp only [Finset.mem_union] at *; rw [← huniv]; simp; tauto
  obtain ⟨H2, hle2, hbip2, hc2⟩ := cut_two_part_eq_eAB G B C A hBC hAB.symm hAC.symm huniv2 hBi hCi hAi
  have huniv3 : C ∪ A ∪ B = univ := by ext x; simp only [Finset.mem_union] at *; rw [← huniv]; simp; tauto
  obtain ⟨H3, hle3, hbip3, hc3⟩ := cut_two_part_eq_eAB G C A B hAC.symm hBC.symm hAB huniv3 hCi hAi hBi
  rcases le_total (eABVal G B C) (eABVal G C A) with h12 | h21
  · rcases le_total (eABVal G B C) (eABVal G A B) with h13 | h31
    · exact ⟨H1, hle1, hbip1, by omega⟩
    · exact ⟨H3, hle3, hbip3, by omega⟩
  · rcases le_total (eABVal G C A) (eABVal G A B) with h23 | h32
    · exact ⟨H2, hle2, hbip2, by omega⟩
    · exact ⟨H3, hle3, hbip3, by omega⟩

lemma cCodeg_le_dAB {V : Type} [Fintype V] (G : SimpleGraph V) (A B : Finset V) (v z : V) :
    cCodeg G A B v z ≤ dAB G A B z := by
  unfold cCodeg dAB Lset
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter] at hx ⊢
  exact ⟨hx.1.1, hx.2⟩

lemma card_Rset_filter_adj {V : Type} [Fintype V] (G : SimpleGraph V) (A B : Finset V) (v z : V) :
    ((Rset G A B v).filter (G.Adj z)).card = dAB G A B z - cCodeg G A B v z := by
  unfold Rset dAB cCodeg
  have hpart : (A ∪ B).filter (G.Adj z) =
      (Lset G A B v).filter (G.Adj z) ∪ ((A ∪ B) \ Lset G A B v).filter (G.Adj z) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Lset]
    tauto
  have hdisj : Disjoint ((Lset G A B v).filter (G.Adj z))
      (((A ∪ B) \ Lset G A B v).filter (G.Adj z)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter, Finset.mem_sdiff] at hx1 hx2
    exact hx2.1.2 hx1.1
  have hcard := congrArg Finset.card hpart
  rw [Finset.card_union_of_disjoint hdisj] at hcard
  omega

theorem ns_bipartite_le {V : Type} [Fintype V] (G : SimpleGraph V) (hG : G.CliqueFree 3)
    (A B C : Finset V)
    (_hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (huniv : A ∪ B ∪ C = univ)
    (hAi : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (hBi : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y)
    (hCi : ∀ x ∈ C, ∀ y ∈ C, ¬ G.Adj x y)
    (v : V) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ nsVal G A B C v := by
  let S : Finset V := Lset G A B v ∪ C.filter (fun z => cCodeg G A B v z ≤ dAB G A B z - cCodeg G A B v z)
  obtain ⟨H, hle, hbip, hcard⟩ := cut_graph G S
  refine ⟨H, hle, hbip, ?_⟩
  rw [hcard]
  let p1Pairs : Finset (V × V) := ((A \ Lset G A B v) ×ˢ (B \ Lset G A B v)).filter (fun p => G.Adj p.1 p.2)
  let p1Edges : Finset (Sym2 V) := p1Pairs.image (fun p => s(p.1, p.2))
  let gSet (z : V) : Finset V := (A ∪ B).filter (fun u => G.Adj z u ∧ (z ∈ S ↔ u ∈ S))
  let p2Edges (z : V) : Finset (Sym2 V) := (gSet z).image (fun u => s(z, u))
  have hS_AB : ∀ u ∈ A ∪ B, u ∈ S ↔ u ∈ Lset G A B v := by
    intro u hu
    simp only [S, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (h | ⟨huC, _⟩)
      · exact h
      · exfalso
        simp only [Finset.mem_union] at hu
        rcases hu with hu | hu
        · exact Finset.disjoint_left.1 hAC hu huC
        · exact Finset.disjoint_left.1 hBC hu huC
    · intro h; left; exact h
  have hS_C : ∀ z ∈ C, z ∈ S ↔ cCodeg G A B v z ≤ dAB G A B z - cCodeg G A B v z := by
    intro z hz
    simp only [S, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (hzL | ⟨_, hle'⟩)
      · exfalso
        have hzAB : z ∈ A ∪ B := (Finset.mem_filter.1 hzL).1
        rw [Finset.mem_union] at hzAB
        rcases hzAB with hzAB | hzAB
        · exact Finset.disjoint_left.1 hAC hzAB hz
        · exact Finset.disjoint_left.1 hBC hzAB hz
      · exact hle'
    · intro hle'; right; exact ⟨hz, hle'⟩
  have hsub : G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S)) ⊆
      p1Edges ∪ C.biUnion p2Edges := by
    intro e he
    induction e using Sym2.ind with | _ x y =>
    rw [Finset.mem_filter, mem_edgeFinset, same_mk] at he
    rcases he with ⟨hxy, hiff⟩
    have hx : x ∈ A ∪ B ∪ C := by rw [huniv]; exact Finset.mem_univ x
    have hy : y ∈ A ∪ B ∪ C := by rw [huniv]; exact Finset.mem_univ y
    simp only [Finset.mem_union] at hx hy
    have hnoL : ∀ a ∈ A ∪ B, ∀ b ∈ A ∪ B, G.Adj a b → (a ∈ S ↔ b ∈ S) →
        a ∉ Lset G A B v ∧ b ∉ Lset G A B v := by
      intro a ha b hb hab habS
      have haL : a ∈ S ↔ a ∈ Lset G A B v := hS_AB a ha
      have hbL : b ∈ S ↔ b ∈ Lset G A B v := hS_AB b hb
      have heq : a ∈ Lset G A B v ↔ b ∈ Lset G A B v := (haL.symm.trans habS).trans hbL
      constructor
      · intro ha'
        have hb' := heq.1 ha'
        exact tri hG (Finset.mem_filter.1 ha').2 (Finset.mem_filter.1 hb').2 hab
      · intro hb'
        have ha' := heq.2 hb'
        exact tri hG (Finset.mem_filter.1 ha').2 (Finset.mem_filter.1 hb').2 hab
    have hmem1 : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b → (a ∈ S ↔ b ∈ S) → s(a, b) ∈ p1Edges := by
      intro a ha b hb hab habS
      obtain ⟨haL, hbL⟩ := hnoL a (Finset.mem_union_left B ha) b (Finset.mem_union_right A hb) hab habS
      refine Finset.mem_image.2 ⟨(a, b), ?_, rfl⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_sdiff.2 ⟨ha, haL⟩, Finset.mem_sdiff.2 ⟨hb, hbL⟩⟩, hab⟩
    have hmem2 : ∀ z ∈ C, ∀ u ∈ A ∪ B, G.Adj z u → (z ∈ S ↔ u ∈ S) → s(z, u) ∈ C.biUnion p2Edges := by
      intro z hz u hu hzu hzS
      refine Finset.mem_biUnion.2 ⟨z, hz, Finset.mem_image.2 ⟨u, ?_, rfl⟩⟩
      exact Finset.mem_filter.2 ⟨hu, hzu, hzS⟩
    rcases hx with (hx | hx) | hx <;> rcases hy with (hy | hy) | hy
    · exact absurd hxy (hAi x hx y hy)
    · exact Finset.mem_union_left _ (hmem1 x hx y hy hxy hiff)
    · exact Finset.mem_union_right _ (by rw [Sym2.eq_swap]; exact hmem2 y hy x (Finset.mem_union_left B hx) hxy.symm hiff.symm)
    · exact Finset.mem_union_left _ (by rw [Sym2.eq_swap]; exact hmem1 y hy x hx hxy.symm hiff.symm)
    · exact absurd hxy (hBi x hx y hy)
    · exact Finset.mem_union_right _ (by rw [Sym2.eq_swap]; exact hmem2 y hy x (Finset.mem_union_right A hx) hxy.symm hiff.symm)
    · exact Finset.mem_union_right _ (hmem2 x hx y (Finset.mem_union_left B hy) hxy hiff)
    · exact Finset.mem_union_right _ (hmem2 x hx y (Finset.mem_union_right A hy) hxy hiff)
    · exact absurd hxy (hCi x hx y hy)
  have hp2_card : ∀ z ∈ C, (gSet z).card = min (cCodeg G A B v z) (dAB G A B z - cCodeg G A B v z) := by
    intro z hz
    by_cases hzs : z ∈ S
    · have hle' := (hS_C z hz).1 hzs
      rw [min_eq_left hle']
      unfold cCodeg gSet Lset
      congr 1
      ext u
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨huAB, hzu, hiff⟩
        have huS : u ∈ S := hiff.1 hzs
        exact ⟨⟨huAB, ((hS_AB u huAB).1 huS |> fun h => (Finset.mem_filter.1 h).2)⟩, hzu⟩
      · rintro ⟨⟨huAB, hvu⟩, hzu⟩
        have huL : u ∈ Lset G A B v := Finset.mem_filter.2 ⟨huAB, hvu⟩
        exact ⟨huAB, hzu, ⟨fun _ => (hS_AB u huAB).2 huL, fun _ => hzs⟩⟩
    · have hgt : dAB G A B z - cCodeg G A B v z < cCodeg G A B v z := by
        by_contra hle'
        push Not at hle'
        exact hzs ((hS_C z hz).2 hle')
      rw [min_eq_right (le_of_lt hgt), ← card_Rset_filter_adj]
      unfold Rset gSet
      congr 1
      ext u
      simp only [Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro ⟨huAB, hzu, hiff⟩
        refine ⟨⟨huAB, ?_⟩, hzu⟩
        intro huL
        exact hzs (hiff.2 ((hS_AB u huAB).2 huL))
      · rintro ⟨⟨huAB, huL⟩, hzu⟩
        refine ⟨huAB, hzu, ⟨fun hzS => absurd hzS hzs, fun huS => absurd ((hS_AB u huAB).1 huS) huL⟩⟩
  have hle_sum : (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card ≤
      p1Edges.card + ∑ z ∈ C, (p2Edges z).card :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
  have hp1_le : p1Edges.card ≤ p1Val G A B v := Finset.card_image_le
  have hp2_le : ∑ z ∈ C, (p2Edges z).card ≤ p2Val G A B C v := by
    unfold p2Val
    refine Finset.sum_le_sum fun z hz => ?_
    calc (p2Edges z).card ≤ (gSet z).card := Finset.card_image_le
      _ = min (cCodeg G A B v z) (dAB G A B z - cCodeg G A B v z) := hp2_card z hz
  unfold nsVal
  omega

lemma cCodeg_split {V : Type} [Fintype V] (G : SimpleGraph V) (A B : Finset V) (hAB : Disjoint A B)
    (v z : V) :
    cCodeg G A B v z = cPart G A v z + cPart G B v z := by
  unfold cCodeg cPart Lset
  have hun : ((A ∪ B).filter (G.Adj v)).filter (G.Adj z) =
      A.filter (fun x => G.Adj v x ∧ G.Adj z x) ∪ B.filter (fun x => G.Adj v x ∧ G.Adj z x) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_union]
    tauto
  have hdisj : Disjoint (A.filter (fun x => G.Adj v x ∧ G.Adj z x))
      (B.filter (fun x => G.Adj v x ∧ G.Adj z x)) :=
    Finset.disjoint_filter_filter hAB
  change ((Lset G A B v).filter (G.Adj z)).card = _
  unfold Lset
  rw [hun, Finset.card_union_of_disjoint hdisj]

lemma cCodeg_symm {V : Type} [Fintype V] (G : SimpleGraph V) (A B : Finset V) (v z : V) :
    cCodeg G A B v z = cCodeg G A B z v := by
  unfold cCodeg Lset
  congr 1
  ext x
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨⟨hx, hvx⟩, hzx⟩ => ⟨⟨hx, hzx⟩, hvx⟩, fun ⟨⟨hx, hzx⟩, hvx⟩ => ⟨⟨hx, hvx⟩, hzx⟩⟩

lemma codeg_l2_lower_bound {V : Type} [Fintype V] (G : SimpleGraph V) (hG : G.CliqueFree 3)
    (A B C : Finset V) (hAB : Disjoint A B) :
    4 * (∑ z ∈ C, dPart G A z * dPart G B z) ^ 2 ≤
      (A.card * B.card - eABVal G A B) * ∑ v ∈ C, ∑ z ∈ C, cCodeg G A B v z ^ 2 := by
  let nonE := (A ×ˢ B).filter (fun p => ¬ G.Adj p.1 p.2)
  let k (ab : V × V) : ℕ := (C.filter (fun z => G.Adj z ab.1 ∧ G.Adj z ab.2)).card
  have hsum_k : ∑ z ∈ C, dPart G A z * dPart G B z = ∑ ab ∈ nonE, k ab := by
    have h1 : ∀ z ∈ C, dPart G A z * dPart G B z =
        ∑ ab ∈ nonE, if G.Adj z ab.1 ∧ G.Adj z ab.2 then 1 else 0 := by
      intro z _
      unfold dPart
      rw [← Finset.card_product]
      have hsub : (A.filter (G.Adj z)) ×ˢ (B.filter (G.Adj z)) =
          nonE.filter (fun ab => G.Adj z ab.1 ∧ G.Adj z ab.2) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_product, Finset.mem_filter, nonE]
        constructor
        · rintro ⟨⟨ha, hza⟩, ⟨hb, hzb⟩⟩
          exact ⟨⟨⟨ha, hb⟩, fun hab => tri hG hza hzb hab⟩, hza, hzb⟩
        · rintro ⟨⟨⟨ha, hb⟩, _⟩, hza, hzb⟩
          exact ⟨⟨ha, hza⟩, ⟨hb, hzb⟩⟩
      rw [hsub, Finset.card_filter]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun ab _ => ?_
    simp only [k, Finset.card_filter]
  have hnonE_card : nonE.card = A.card * B.card - eABVal G A B := by
    unfold nonE eABVal
    have hpart : A ×ˢ B = (A ×ˢ B).filter (fun p => G.Adj p.1 p.2) ∪
        (A ×ˢ B).filter (fun p => ¬ G.Adj p.1 p.2) := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint ((A ×ˢ B).filter (fun p => G.Adj p.1 p.2))
        ((A ×ˢ B).filter (fun p => ¬ G.Adj p.1 p.2)) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter] at hp1 hp2
      exact hp2.2 hp1.2
    have hc := congrArg Finset.card hpart
    rw [Finset.card_product, Finset.card_union_of_disjoint hdisj] at hc
    omega
  have hcs_Q : ((∑ ab ∈ nonE, (k ab : ℚ)) ^ 2) ≤ (nonE.card : ℚ) * ∑ ab ∈ nonE, (k ab : ℚ) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq nonE (fun _ => (1 : ℚ)) (fun ab => (k ab : ℚ))
    simpa using h
  have hcs : (∑ ab ∈ nonE, k ab) ^ 2 ≤ nonE.card * ∑ ab ∈ nonE, k ab ^ 2 := by
    exact_mod_cast hcs_Q
  have hsum_k2_le : ∑ ab ∈ nonE, k ab ^ 2 ≤ ∑ v ∈ C, ∑ z ∈ C, cPart G A v z * cPart G B v z := by
    have hk_le : ∑ ab ∈ nonE, k ab ^ 2 ≤ ∑ ab ∈ A ×ˢ B, k ab ^ 2 :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    refine hk_le.trans_eq ?_
    have hpow : ∀ ab ∈ A ×ˢ B, k ab ^ 2 =
        ∑ v ∈ C, ∑ z ∈ C,
          (if (G.Adj v ab.1 ∧ G.Adj z ab.1) then 1 else 0) *
          (if (G.Adj v ab.2 ∧ G.Adj z ab.2) then 1 else 0) := by
      intro ab _
      rw [sq]
      simp only [k, Finset.card_filter]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hva : G.Adj v ab.1 <;> by_cases hvb : G.Adj v ab.2 <;>
        by_cases hza : G.Adj z ab.1 <;> by_cases hzb : G.Adj z ab.2 <;> simp [hva, hvb, hza, hzb]
    rw [Finset.sum_congr rfl hpow, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_product, Finset.sum_comm (s := A)]
    unfold cPart
    simp only [Finset.card_filter, Finset.sum_mul, Finset.mul_sum]
  have h4_le : 4 * ∑ v ∈ C, ∑ z ∈ C, cPart G A v z * cPart G B v z ≤
      ∑ v ∈ C, ∑ z ∈ C, cCodeg G A B v z ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [cCodeg_split G A B hAB v z]
    have hZ : 4 * ((cPart G A v z : ℤ) * (cPart G B v z : ℤ)) ≤
        ((cPart G A v z : ℤ) + (cPart G B v z : ℤ)) ^ 2 := by
      nlinarith [sq_nonneg ((cPart G A v z : ℤ) - (cPart G B v z : ℤ))]
    exact_mod_cast hZ
  calc 4 * (∑ z ∈ C, dPart G A z * dPart G B z) ^ 2
      = 4 * (∑ ab ∈ nonE, k ab) ^ 2 := by rw [hsum_k]
    _ ≤ 4 * (nonE.card * ∑ ab ∈ nonE, k ab ^ 2) := Nat.mul_le_mul_left 4 hcs
    _ = (A.card * B.card - eABVal G A B) * (4 * ∑ ab ∈ nonE, k ab ^ 2) := by
        rw [hnonE_card]; ring
    _ ≤ (A.card * B.card - eABVal G A B) *
          (4 * ∑ v ∈ C, ∑ z ∈ C, cPart G A v z * cPart G B v z) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 4 hsum_k2_le)
    _ ≤ (A.card * B.card - eABVal G A B) * ∑ v ∈ C, ∑ z ∈ C, cCodeg G A B v z ^ 2 :=
        Nat.mul_le_mul_left _ h4_le

lemma pair_min_symm_le_rat (dw dz c : ℚ) (hcw : c ≤ dw) (hcz : c ≤ dz) (hc0 : 0 ≤ c) :
    dw * min c (dz - c) + dz * min c (dw - c) ≤ 2 * (dw + dz) * c - 4 * c ^ 2 := by
  by_cases hw : c ≤ dw - c <;> by_cases hz : c ≤ dz - c
  · rw [min_eq_left hz, min_eq_left hw]
    nlinarith
  · rw [min_eq_right (le_of_not_ge hz), min_eq_left hw]
    have h1 : 0 ≤ (dw - 2 * c) * (3 * c - dz) + c * (2 * c - dz) := by
      nlinarith
    linarith
  · rw [min_eq_left hz, min_eq_right (le_of_not_ge hw)]
    have h1 : 0 ≤ (dz - 2 * c) * (3 * c - dw) + c * (2 * c - dw) := by
      nlinarith
    linarith
  · rw [min_eq_right (le_of_not_ge hz), min_eq_right (le_of_not_ge hw)]
    have h1 : 0 ≤ (2 * c - dw) * (dz - c) + (2 * c - dz) * (dw - c) := by
      nlinarith
    linarith

lemma dsym_class_sum_bound {V : Type} [Fintype V] (G : SimpleGraph V) (A B C : Finset V) :
    ∑ w ∈ C, (dAB G A B w : ℚ) * (nsVal G A B C w : ℚ) ≤
      (∑ w ∈ C, (dAB G A B w : ℚ) * (p1Val G A B w : ℚ)) +
        2 * (∑ w ∈ C, ∑ z ∈ C, (dAB G A B w : ℚ) * (cCodeg G A B w z : ℚ)) -
        2 * (∑ w ∈ C, ∑ z ∈ C, (cCodeg G A B w z : ℚ) ^ 2) := by
  have hns : ∀ w ∈ C, (dAB G A B w : ℚ) * (nsVal G A B C w : ℚ) =
      (dAB G A B w : ℚ) * (p1Val G A B w : ℚ) +
        ∑ z ∈ C, (dAB G A B w : ℚ) * ((min (cCodeg G A B w z) (dAB G A B z - cCodeg G A B w z) : ℕ) : ℚ) := by
    intro w _
    unfold nsVal p2Val
    push_cast
    rw [mul_add, Finset.mul_sum]
  rw [Finset.sum_congr rfl hns, Finset.sum_add_distrib]
  have h2min : 2 * ∑ w ∈ C, ∑ z ∈ C,
      (dAB G A B w : ℚ) * ((min (cCodeg G A B w z) (dAB G A B z - cCodeg G A B w z) : ℕ) : ℚ) ≤
      4 * ∑ w ∈ C, ∑ z ∈ C, (dAB G A B w : ℚ) * (cCodeg G A B w z : ℚ) -
        4 * ∑ w ∈ C, ∑ z ∈ C, (cCodeg G A B w z : ℚ) ^ 2 := by
    have hswap : ∑ w ∈ C, ∑ z ∈ C,
        (dAB G A B z : ℚ) * ((min (cCodeg G A B w z) (dAB G A B w - cCodeg G A B w z) : ℕ) : ℚ) =
        ∑ w ∈ C, ∑ z ∈ C,
          (dAB G A B w : ℚ) * ((min (cCodeg G A B w z) (dAB G A B z - cCodeg G A B w z) : ℕ) : ℚ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun z _ => ?_
      rw [cCodeg_symm G A B z w]
    have hpair_sum : 2 * ∑ w ∈ C, ∑ z ∈ C,
        (dAB G A B w : ℚ) * ((min (cCodeg G A B w z) (dAB G A B z - cCodeg G A B w z) : ℕ) : ℚ) =
        ∑ w ∈ C, ∑ z ∈ C,
          ((dAB G A B w : ℚ) * ((min (cCodeg G A B w z) (dAB G A B z - cCodeg G A B w z) : ℕ) : ℚ) +
           (dAB G A B z : ℚ) * ((min (cCodeg G A B w z) (dAB G A B w - cCodeg G A B w z) : ℕ) : ℚ)) := by
      simp only [Finset.sum_add_distrib, hswap]
      ring
    rw [hpair_sum]
    have hle_pt : ∀ w ∈ C, ∀ z ∈ C,
        ((dAB G A B w : ℚ) * ((min (cCodeg G A B w z) (dAB G A B z - cCodeg G A B w z) : ℕ) : ℚ) +
         (dAB G A B z : ℚ) * ((min (cCodeg G A B w z) (dAB G A B w - cCodeg G A B w z) : ℕ) : ℚ)) ≤
        2 * ((dAB G A B w : ℚ) + (dAB G A B z : ℚ)) * (cCodeg G A B w z : ℚ) -
          4 * (cCodeg G A B w z : ℚ) ^ 2 := by
      intro w _ z _
      have hcw_N : cCodeg G A B w z ≤ dAB G A B w := by
        rw [cCodeg_symm]; exact cCodeg_le_dAB G A B z w
      have hcz_N : cCodeg G A B w z ≤ dAB G A B z := cCodeg_le_dAB G A B w z
      have hcw : (cCodeg G A B w z : ℚ) ≤ (dAB G A B w : ℚ) := Nat.cast_le.2 hcw_N
      have hcz : (cCodeg G A B w z : ℚ) ≤ (dAB G A B z : ℚ) := Nat.cast_le.2 hcz_N
      have hm1 : ((min (cCodeg G A B w z) (dAB G A B z - cCodeg G A B w z) : ℕ) : ℚ) =
          min (cCodeg G A B w z : ℚ) ((dAB G A B z : ℚ) - (cCodeg G A B w z : ℚ)) := by
        rw [Nat.cast_min, Nat.cast_sub hcz_N]
      have hm2 : ((min (cCodeg G A B w z) (dAB G A B w - cCodeg G A B w z) : ℕ) : ℚ) =
          min (cCodeg G A B w z : ℚ) ((dAB G A B w : ℚ) - (cCodeg G A B w z : ℚ)) := by
        rw [Nat.cast_min, Nat.cast_sub hcw_N]
      rw [hm1, hm2]
      exact pair_min_symm_le_rat (dAB G A B w) (dAB G A B z) (cCodeg G A B w z) hcw hcz (Nat.cast_nonneg _)
    have hsum_le : ∑ w ∈ C, ∑ z ∈ C,
        ((dAB G A B w : ℚ) * ((min (cCodeg G A B w z) (dAB G A B z - cCodeg G A B w z) : ℕ) : ℚ) +
         (dAB G A B z : ℚ) * ((min (cCodeg G A B w z) (dAB G A B w - cCodeg G A B w z) : ℕ) : ℚ)) ≤
        ∑ w ∈ C, ∑ z ∈ C,
          (2 * ((dAB G A B w : ℚ) + (dAB G A B z : ℚ)) * (cCodeg G A B w z : ℚ) -
            4 * (cCodeg G A B w z : ℚ) ^ 2) :=
      Finset.sum_le_sum fun w hw => Finset.sum_le_sum fun z hz => hle_pt w hw z hz
    have h_eq_rhs : ∑ w ∈ C, ∑ z ∈ C,
        (2 * ((dAB G A B w : ℚ) + (dAB G A B z : ℚ)) * (cCodeg G A B w z : ℚ) -
          4 * (cCodeg G A B w z : ℚ) ^ 2) =
        4 * ∑ w ∈ C, ∑ z ∈ C, (dAB G A B w : ℚ) * (cCodeg G A B w z : ℚ) -
          4 * ∑ w ∈ C, ∑ z ∈ C, (cCodeg G A B w z : ℚ) ^ 2 := by
      have hsym_sum : ∑ w ∈ C, ∑ z ∈ C, (dAB G A B z : ℚ) * (cCodeg G A B w z : ℚ) =
          ∑ w ∈ C, ∑ z ∈ C, (dAB G A B w : ℚ) * (cCodeg G A B w z : ℚ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun z _ => ?_
        rw [cCodeg_symm G A B z w]
      simp only [Finset.sum_sub_distrib]
      have hsplit : ∑ w ∈ C, ∑ z ∈ C, 2 * ((dAB G A B w : ℚ) + (dAB G A B z : ℚ)) * (cCodeg G A B w z : ℚ) =
          2 * ∑ w ∈ C, ∑ z ∈ C, (dAB G A B w : ℚ) * (cCodeg G A B w z : ℚ) +
          2 * ∑ w ∈ C, ∑ z ∈ C, (dAB G A B z : ℚ) * (cCodeg G A B w z : ℚ) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun z _ => by ring
      rw [hsplit, hsym_sum]
      simp_rw [← Finset.mul_sum]
      ring
    linarith
  linarith

/-! ## Section 2: Three-class cyclic D_sym combination and rational inequalities -/

noncomputable def cls {V : Type} [Fintype V] (col : V → Fin 3) (i : Fin 3) : Finset V :=
  (univ : Finset V).filter (fun v => col v = i)

noncomputable def d1 {V : Type} [Fintype V] (G : SimpleGraph V) (col : V → Fin 3) (x : V) : ℕ :=
  ((cls col (col x + 1)).filter (G.Adj x)).card

noncomputable def d2 {V : Type} [Fintype V] (G : SimpleGraph V) (col : V → Fin 3) (x : V) : ℕ :=
  ((cls col (col x + 2)).filter (G.Adj x)).card

noncomputable def dirPair {V : Type} [Fintype V] (G : SimpleGraph V) (col : V → Fin 3) (i : Fin 3) :
    Finset (V × V) :=
  ((cls col i) ×ˢ (cls col (i + 1))).filter (fun p => G.Adj p.1 p.2)

lemma cls_disjoint {V : Type} [Fintype V] (col : V → Fin 3) {i j : Fin 3} (hij : i ≠ j) :
    Disjoint (cls col i) (cls col j) := by
  rw [Finset.disjoint_left]
  intro x hxi hxj
  simp only [cls, Finset.mem_filter] at hxi hxj
  exact hij (hxi.2.symm.trans hxj.2)

lemma cls_union {V : Type} [Fintype V] (col : V → Fin 3) (i : Fin 3) :
    cls col i ∪ cls col (i + 1) ∪ cls col (i + 2) = univ := by
  ext x
  simp only [cls, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  rcases fin3_exhaust i (col x) with h | h | h
  · left; left; exact h
  · left; right; exact h
  · right; exact h

lemma cls_indep {V : Type} [Fintype V] {G : SimpleGraph V} {col : V → Fin 3}
    (hcol : ∀ x y, G.Adj x y → col x ≠ col y) (i : Fin 3) :
    ∀ x ∈ cls col i, ∀ y ∈ cls col i, ¬ G.Adj x y := by
  intro x hx y hy hxy
  simp only [cls, Finset.mem_filter] at hx hy
  exact hcol x y hxy (hx.2.trans hy.2.symm)

lemma sum_univ_eq_sum_fin3_cls {V : Type} [Fintype V] (col : V → Fin 3) (f : V → ℚ) :
    ∑ x : V, f x = ∑ i : Fin 3, ∑ x ∈ cls col i, f x := by
  have h0 := cls_union col 0
  have h01 := cls_disjoint col (fin3_distinct 0).1
  have h02 := cls_disjoint col (fin3_distinct 0).2.1
  have h12 := cls_disjoint col (fin3_distinct 0).2.2
  rw [← h0, Finset.sum_union (Finset.disjoint_union_left.2 ⟨h02, h12⟩),
      Finset.sum_union h01, sum_fin3]
  rfl

lemma card_V_eq_3m {V : Type} [Fintype V] (col : V → Fin 3) {m : ℕ}
    (hsz : ∀ k : Fin 3, (cls col k).card = m) : Fintype.card V = 3 * m := by
  rw [← Finset.card_univ, ← cls_union col 0]
  have h01 := cls_disjoint col (fin3_distinct 0).1
  have h02 := cls_disjoint col (fin3_distinct 0).2.1
  have h12 := cls_disjoint col (fin3_distinct 0).2.2
  have h01' : (0 : Fin 3) + 1 = 1 := rfl
  have h02' : (0 : Fin 3) + 2 = 2 := rfl
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨h02, h12⟩),
      Finset.card_union_of_disjoint h01, h01', h02', hsz 0, hsz 1, hsz 2]
  ring

lemma dPart_cls_eq_d1 {V : Type} [Fintype V] (G : SimpleGraph V) (col : V → Fin 3)
    {i : Fin 3} {x : V} (hx : x ∈ cls col i) :
    dPart G (cls col (i + 1)) x = d1 G col x := by
  have hc : col x = i := (Finset.mem_filter.1 hx).2
  unfold dPart d1
  rw [hc]

lemma dPart_cls_eq_d2 {V : Type} [Fintype V] (G : SimpleGraph V) (col : V → Fin 3)
    {i : Fin 3} {x : V} (hx : x ∈ cls col i) :
    dPart G (cls col (i + 2)) x = d2 G col x := by
  have hc : col x = i := (Finset.mem_filter.1 hx).2
  unfold dPart d2
  rw [hc]

lemma dAB_cls_eq {V : Type} [Fintype V] (G : SimpleGraph V) (col : V → Fin 3)
    {i : Fin 3} {w : V} (hw : w ∈ cls col i) :
    dAB G (cls col (i + 1)) (cls col (i + 2)) w = d1 G col w + d2 G col w := by
  have h12 := cls_disjoint col (fin3_distinct i).2.2
  unfold dAB
  have hun : (cls col (i + 1) ∪ cls col (i + 2)).filter (G.Adj w) =
      (cls col (i + 1)).filter (G.Adj w) ∪ (cls col (i + 2)).filter (G.Adj w) := by
    ext u; simp only [Finset.mem_filter, Finset.mem_union]; tauto
  rw [hun, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter h12)]
  have hc : col w = i := (Finset.mem_filter.1 hw).2
  unfold d1 d2
  rw [hc]

lemma sum_dirPair_fst {V : Type} [Fintype V] (G : SimpleGraph V) (col : V → Fin 3)
    (i : Fin 3) (f : V → ℚ) :
    ∑ p ∈ dirPair G col i, f p.1 = ∑ x ∈ cls col i, (d1 G col x : ℚ) * f x := by
  unfold dirPair
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hc : col x = i := (Finset.mem_filter.1 hx).2
  have hind : ∑ y ∈ cls col (i + 1), (if G.Adj x y then f x else 0) =
      (((cls col (col x + 1)).filter (G.Adj x)).card : ℚ) * f x := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hc]
  exact hind

lemma sum_dirPair_snd {V : Type} [Fintype V] (G : SimpleGraph V) (col : V → Fin 3)
    (i : Fin 3) (f : V → ℚ) :
    ∑ p ∈ dirPair G col i, f p.2 = ∑ y ∈ cls col (i + 1), (d2 G col y : ℚ) * f y := by
  unfold dirPair
  rw [Finset.sum_filter, Finset.sum_product_right]
  refine Finset.sum_congr rfl fun y hy => ?_
  have hc : col y = i + 1 := (Finset.mem_filter.1 hy).2
  have hstep' : col y + 2 = i := by rw [hc]; exact (fin3_step i).2.2.1
  have hind : ∑ x ∈ cls col i, (if G.Adj x y then f y else 0) =
      (((cls col (col y + 2)).filter (G.Adj y)).card : ℚ) * f y := by
    have hfilt : (cls col i).filter (fun x => G.Adj x y) = (cls col (col y + 2)).filter (G.Adj y) := by
      ext x
      simp only [Finset.mem_filter, hstep']
      exact and_congr_right fun _ => adj_comm G x y
    rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul]
  exact hind

lemma cyclic_zero_sum_eq_zero {V : Type} [Fintype V] (G : SimpleGraph V) (col : V → Fin 3) :
    ∑ i : Fin 3, ∑ p ∈ dirPair G col i,
      ((d2 G col p.1 : ℚ) * ((d1 G col p.1 : ℚ) - (d2 G col p.1 : ℚ)) -
       (d1 G col p.2 : ℚ) * ((d1 G col p.2 : ℚ) - (d2 G col p.2 : ℚ))) = 0 := by
  have h1 : ∀ i : Fin 3, ∑ p ∈ dirPair G col i,
      ((d2 G col p.1 : ℚ) * ((d1 G col p.1 : ℚ) - (d2 G col p.1 : ℚ)) -
       (d1 G col p.2 : ℚ) * ((d1 G col p.2 : ℚ) - (d2 G col p.2 : ℚ))) =
      (∑ x ∈ cls col i, (d1 G col x : ℚ) * ((d2 G col x : ℚ) * ((d1 G col x : ℚ) - (d2 G col x : ℚ)))) -
      (∑ y ∈ cls col (i + 1), (d2 G col y : ℚ) * ((d1 G col y : ℚ) * ((d1 G col y : ℚ) - (d2 G col y : ℚ)))) := by
    intro i
    rw [Finset.sum_sub_distrib,
        sum_dirPair_fst G col i (fun x => (d2 G col x : ℚ) * ((d1 G col x : ℚ) - (d2 G col x : ℚ))),
        sum_dirPair_snd G col i (fun y => (d1 G col y : ℚ) * ((d1 G col y : ℚ) - (d2 G col y : ℚ)))]
  rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_sub_distrib]
  simp only [sum_fin3]
  have hshift0 : (0 : Fin 3) + 1 = 1 := rfl
  have hshift1 : (1 : Fin 3) + 1 = 2 := rfl
  have hshift2 : (2 : Fin 3) + 1 = 0 := rfl
  rw [hshift0, hshift1, hshift2]
  have heq (i : Fin 3) : (∑ y ∈ cls col i, (d2 G col y : ℚ) * ((d1 G col y : ℚ) * ((d1 G col y : ℚ) - (d2 G col y : ℚ)))) =
      ∑ x ∈ cls col i, (d1 G col x : ℚ) * ((d2 G col x : ℚ) * ((d1 G col x : ℚ) - (d2 G col x : ℚ))) := by
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [heq 0, heq 1, heq 2]
  ring
lemma dirPair_deg_sum_le {V : Type} [Fintype V] (G : SimpleGraph V) (hG : G.CliqueFree 3)
    (col : V → Fin 3) {m : ℕ} (hsz : ∀ k : Fin 3, (cls col k).card = m)
    {i : Fin 3} {p : V × V} (hp : p ∈ dirPair G col i) :
    d2 G col p.1 + d1 G col p.2 ≤ m := by
  simp only [dirPair, Finset.mem_filter, Finset.mem_product] at hp
  rcases hp with ⟨⟨hp1, hp2⟩, hadj⟩
  have h1c : col p.1 = i := (Finset.mem_filter.1 hp1).2
  have h2c : col p.2 = i + 1 := (Finset.mem_filter.1 hp2).2
  have hc1 : col p.1 + 2 = i + 2 := by rw [h1c]
  have hc2 : col p.2 + 1 = i + 2 := by rw [h2c]; exact (fin3_step i).1
  unfold d2 d1
  rw [hc1, hc2]
  have hdisj : Disjoint ((cls col (i + 2)).filter (G.Adj p.1)) ((cls col (i + 2)).filter (G.Adj p.2)) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    simp only [Finset.mem_filter] at hz1 hz2
    exact tri hG hadj hz1.2 hz2.2
  have hun : (cls col (i + 2)).filter (G.Adj p.1) ∪ (cls col (i + 2)).filter (G.Adj p.2) ⊆
      cls col (i + 2) :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  calc ((cls col (i + 2)).filter (G.Adj p.1)).card + ((cls col (i + 2)).filter (G.Adj p.2)).card
      = ((cls col (i + 2)).filter (G.Adj p.1) ∪ (cls col (i + 2)).filter (G.Adj p.2)).card :=
        (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ (cls col (i + 2)).card := Finset.card_le_card hun
    _ = m := hsz (i + 2)

lemma edgeFinset_card_eq_sum_dirPair {V : Type} [Fintype V] (G : SimpleGraph V) (col : V → Fin 3)
    (hcol : ∀ x y, G.Adj x y → col x ≠ col y) :
    (G.edgeFinset.card : ℚ) = ∑ i : Fin 3, ((dirPair G col i).card : ℚ) := by
  have he := edgeFinset_card_three_part G (cls col 0) (cls col 1) (cls col 2)
    (cls_disjoint col (fin3_distinct 0).1)
    (cls_disjoint col (fin3_distinct 0).2.1)
    (cls_disjoint col (fin3_distinct 0).2.2)
    (cls_union col 0) (cls_indep hcol 0) (cls_indep hcol 1) (cls_indep hcol 2)
  have hdir : ∀ i : Fin 3, (dirPair G col i).card = eABVal G (cls col i) (cls col (i + 1)) := fun _ => rfl
  have h01 : (0 : Fin 3) + 1 = 1 := rfl
  have h12 : (1 : Fin 3) + 1 = 2 := rfl
  have h20 : (2 : Fin 3) + 1 = 0 := rfl
  rw [sum_fin3, hdir 0, hdir 1, hdir 2, h01, h12, h20]
  exact_mod_cast he

lemma sum_d1_eq_E {V : Type} [Fintype V] (G : SimpleGraph V) (col : V → Fin 3)
    (hcol : ∀ x y, G.Adj x y → col x ≠ col y) :
    ∑ x : V, (d1 G col x : ℚ) = G.edgeFinset.card := by
  have h1 : ∀ i : Fin 3, ((dirPair G col i).card : ℚ) = ∑ x ∈ cls col i, (d1 G col x : ℚ) := by
    intro i
    have h := sum_dirPair_fst G col i (fun _ => (1 : ℚ))
    simpa using h
  rw [edgeFinset_card_eq_sum_dirPair G col hcol, Finset.sum_congr rfl (fun i _ => h1 i),
      ← sum_univ_eq_sum_fin3_cls col (fun x => (d1 G col x : ℚ))]

lemma sum_d2_eq_E {V : Type} [Fintype V] (G : SimpleGraph V) (col : V → Fin 3)
    (hcol : ∀ x y, G.Adj x y → col x ≠ col y) :
    ∑ x : V, (d2 G col x : ℚ) = G.edgeFinset.card := by
  have h1 : ∀ i : Fin 3, ((dirPair G col i).card : ℚ) = ∑ y ∈ cls col (i + 1), (d2 G col y : ℚ) := by
    intro i
    have h := sum_dirPair_snd G col i (fun _ => (1 : ℚ))
    simpa using h
  rw [edgeFinset_card_eq_sum_dirPair G col hcol, Finset.sum_congr rfl (fun i _ => h1 i),
      sum_univ_eq_sum_fin3_cls col (fun x => (d2 G col x : ℚ))]
  rw [sum_fin3, sum_fin3]
  have h01 : (0 : Fin 3) + 1 = 1 := rfl
  have h12 : (1 : Fin 3) + 1 = 2 := rfl
  have h20 : (2 : Fin 3) + 1 = 0 := rfl
  rw [h01, h12, h20]
  ring

lemma p1Val_plus_cCodeg_class_eq {V : Type} [Fintype V] (G : SimpleGraph V) (hG : G.CliqueFree 3)
    (col : V → Fin 3) (_hcol : ∀ x y, G.Adj x y → col x ≠ col y) (i : Fin 3) :
    let A := cls col (i + 1)
    let B := cls col (i + 2)
    let C := cls col i
    (∑ w ∈ C, (dAB G A B w : ℚ) * (p1Val G A B w : ℚ)) +
      2 * (∑ w ∈ C, ∑ z ∈ C, (dAB G A B w : ℚ) * (cCodeg G A B w z : ℚ)) =
      ((dirPair G col (i + 1)).card : ℚ) * (∑ w ∈ C, (dAB G A B w : ℚ)) +
        ∑ p ∈ dirPair G col i, ((d1 G col p.1 : ℚ) + (d2 G col p.1 : ℚ)) * (2 * (d2 G col p.2 : ℚ) - (d1 G col p.2 : ℚ)) +
        ∑ p ∈ dirPair G col (i + 2), ((d1 G col p.2 : ℚ) + (d2 G col p.2 : ℚ)) * (2 * (d1 G col p.1 : ℚ) - (d2 G col p.1 : ℚ)) := by
  intro A B C
  have hAB : Disjoint A B := cls_disjoint col (fin3_distinct i).2.2
  have hp1_w : ∀ w ∈ C, (p1Val G A B w : ℚ) = ((dirPair G col (i + 1)).card : ℚ) -
      ∑ p ∈ dirPair G col (i + 1), ((if G.Adj w p.1 then (1 : ℚ) else 0) + (if G.Adj w p.2 then 1 else 0)) := by
    intro w _
    unfold p1Val dirPair
    have hset : ((A \ Lset G A B w) ×ˢ (B \ Lset G A B w)).filter (fun p => G.Adj p.1 p.2) =
        ((A ×ˢ B).filter (fun p => G.Adj p.1 p.2)).filter (fun p => ¬ G.Adj w p.1 ∧ ¬ G.Adj w p.2) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff, Lset, Finset.mem_union]
      tauto
    have hstep12 : i + 1 + 1 = i + 2 := (fin3_step i).1
    have hAB_dir : dirPair G col (i + 1) = (A ×ˢ B).filter (fun p => G.Adj p.1 p.2) := by
      unfold dirPair; rw [hstep12]
    rw [hset, ← hAB_dir, Finset.card_filter]
    push_cast
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hadj : G.Adj p.1 p.2 := (Finset.mem_filter.1 hp).2
    by_cases h1 : G.Adj w p.1 <;> by_cases h2 : G.Adj w p.2
    · exact absurd (tri hG h1 h2 hadj) id
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  have hp1_sum : ∑ w ∈ C, (dAB G A B w : ℚ) * (p1Val G A B w : ℚ) =
      ((dirPair G col (i + 1)).card : ℚ) * (∑ w ∈ C, (dAB G A B w : ℚ)) -
        (∑ w ∈ C, ∑ p ∈ dirPair G col (i + 1), if G.Adj w p.1 then (dAB G A B w : ℚ) else 0) -
        (∑ w ∈ C, ∑ p ∈ dirPair G col (i + 1), if G.Adj w p.2 then (dAB G A B w : ℚ) else 0) := by
    have hmul_w : ∀ w ∈ C, (dAB G A B w : ℚ) * (p1Val G A B w : ℚ) =
        (dAB G A B w : ℚ) * ((dirPair G col (i + 1)).card : ℚ) -
          (∑ p ∈ dirPair G col (i + 1), if G.Adj w p.1 then (dAB G A B w : ℚ) else 0) -
          (∑ p ∈ dirPair G col (i + 1), if G.Adj w p.2 then (dAB G A B w : ℚ) else 0) := by
      intro w hw
      rw [hp1_w w hw, mul_sub, Finset.mul_sum]
      have hsub_s : ∑ p ∈ dirPair G col (i + 1), (dAB G A B w : ℚ) *
          ((if G.Adj w p.1 then (1 : ℚ) else 0) + (if G.Adj w p.2 then 1 else 0)) =
          (∑ p ∈ dirPair G col (i + 1), if G.Adj w p.1 then (dAB G A B w : ℚ) else 0) +
          (∑ p ∈ dirPair G col (i + 1), if G.Adj w p.2 then (dAB G A B w : ℚ) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => by
          by_cases h1 : G.Adj w p.1 <;> by_cases h2 : G.Adj w p.2 <;> simp [h1, h2]
          all_goals ring
      rw [hsub_s]
      ring
    rw [Finset.sum_congr rfl hmul_w]
    simp only [Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
  have hsub1 : (∑ w ∈ C, ∑ p ∈ dirPair G col (i + 1), if G.Adj w p.1 then (dAB G A B w : ℚ) else 0) =
      ∑ p ∈ dirPair G col i, ((d1 G col p.1 : ℚ) + (d2 G col p.1 : ℚ)) * (d1 G col p.2 : ℚ) := by
    have hp1_pair : ∀ w ∈ C,
        (∑ p ∈ dirPair G col (i + 1), if G.Adj w p.1 then (dAB G A B w : ℚ) else 0) =
        ∑ a ∈ A, if G.Adj w a then (dAB G A B w : ℚ) * (d1 G col a : ℚ) else 0 := by
      intro w _
      have hdir : dirPair G col (i + 1) = (A ×ˢ B).filter (fun p => G.Adj p.1 p.2) := by
        unfold dirPair; rw [(fin3_step i).1]
      rw [hdir, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun a ha => ?_
      have hda : d1 G col a = (B.filter (G.Adj a)).card := by
        have h' := (dPart_cls_eq_d1 G col ha).symm
        unfold dPart at h'
        rwa [(fin3_step i).1] at h'
      rw [hda, Finset.card_filter, Nat.cast_sum]
      by_cases hwa : G.Adj w a
      · simp only [hwa, ↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by
          by_cases hab : G.Adj a b <;> simp [hab]
      · simp [hwa]
    rw [Finset.sum_congr rfl hp1_pair]
    unfold dirPair
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun w hw => Finset.sum_congr rfl fun a _ => ?_
    rw [dAB_cls_eq G col hw]
    by_cases hwa : G.Adj w a <;> simp [hwa]
  have hsub2 : (∑ w ∈ C, ∑ p ∈ dirPair G col (i + 1), if G.Adj w p.2 then (dAB G A B w : ℚ) else 0) =
      ∑ p ∈ dirPair G col (i + 2), ((d1 G col p.2 : ℚ) + (d2 G col p.2 : ℚ)) * (d2 G col p.1 : ℚ) := by
    have hp2_pair : ∀ w ∈ C,
        (∑ p ∈ dirPair G col (i + 1), if G.Adj w p.2 then (dAB G A B w : ℚ) else 0) =
        ∑ b ∈ B, if G.Adj b w then (dAB G A B w : ℚ) * (d2 G col b : ℚ) else 0 := by
      intro w _
      have hdir : dirPair G col (i + 1) = (A ×ˢ B).filter (fun p => G.Adj p.1 p.2) := by
        unfold dirPair; rw [(fin3_step i).1]
      rw [hdir, Finset.sum_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hdb : d2 G col b = (A.filter (G.Adj b)).card := by
        have h' := (dPart_cls_eq_d2 G col hb).symm
        unfold dPart at h'
        rwa [(fin3_step i).2.2.2] at h'
      rw [hdb, Finset.card_filter, Nat.cast_sum]
      have hadj_bw : G.Adj w b ↔ G.Adj b w := adj_comm G w b
      by_cases hbw : G.Adj b w
      · have hwb : G.Adj w b := hadj_bw.2 hbw
        simp only [hbw, hwb, ↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [adj_comm G a b]
        by_cases hba : G.Adj b a <;> simp [hba]
      · have hwb : ¬ G.Adj w b := fun h => hbw (hadj_bw.1 h)
        simp [hbw, hwb]
    rw [Finset.sum_congr rfl hp2_pair, Finset.sum_comm]
    unfold dirPair
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hc_eq : cls col (i + 2 + 1) = C := by rw [(fin3_step i).2.1]
    rw [hc_eq]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [dAB_cls_eq G col hw]
    by_cases hbw : G.Adj b w <;> simp [hbw]
  have hc_sum_w : ∀ w ∈ C, (∑ z ∈ C, (cCodeg G A B w z : ℚ)) =
      (∑ a ∈ A, if G.Adj w a then (d2 G col a : ℚ) else 0) +
      (∑ b ∈ B, if G.Adj b w then (d1 G col b : ℚ) else 0) := by
    intro w _
    have hc_z : ∀ z ∈ C, (cCodeg G A B w z : ℚ) =
        (∑ a ∈ A, if G.Adj w a ∧ G.Adj z a then (1 : ℚ) else 0) +
        (∑ b ∈ B, if G.Adj w b ∧ G.Adj z b then (1 : ℚ) else 0) := by
      intro z _
      rw [cCodeg_split G A B hAB w z]
      unfold cPart
      push_cast
      simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [Finset.sum_congr rfl hc_z, Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_comm (s := C) (t := B)]
    congr 1
    · refine Finset.sum_congr rfl fun a ha => ?_
      have hd : d2 G col a = (C.filter (G.Adj a)).card := by
        have h' := (dPart_cls_eq_d2 G col ha).symm
        unfold dPart at h'
        rwa [(fin3_step i).2.2.1] at h'
      rw [hd, Finset.card_filter, Nat.cast_sum]
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      by_cases hwa : G.Adj w a
      · simp only [hwa, true_and]
        refine Finset.sum_congr rfl fun z _ => by rw [adj_comm G z a]
      · simp [hwa]
    · refine Finset.sum_congr rfl fun b hb => ?_
      have hd : d1 G col b = (C.filter (G.Adj b)).card := by
        have h' := (dPart_cls_eq_d1 G col hb).symm
        unfold dPart at h'
        rwa [(fin3_step i).2.1] at h'
      rw [hd, Finset.card_filter, Nat.cast_sum]
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rw [adj_comm G b w]
      by_cases hwb : G.Adj w b
      · simp only [hwb, true_and]
        refine Finset.sum_congr rfl fun z _ => by rw [adj_comm G z b]
      · simp [hwb]
  have hc_double : 2 * (∑ w ∈ C, ∑ z ∈ C, (dAB G A B w : ℚ) * (cCodeg G A B w z : ℚ)) =
      (∑ p ∈ dirPair G col i, 2 * ((d1 G col p.1 : ℚ) + (d2 G col p.1 : ℚ)) * (d2 G col p.2 : ℚ)) +
      (∑ p ∈ dirPair G col (i + 2), 2 * ((d1 G col p.2 : ℚ) + (d2 G col p.2 : ℚ)) * (d1 G col p.1 : ℚ)) := by
    have hw_pull : ∀ w ∈ C, ∑ z ∈ C, (dAB G A B w : ℚ) * (cCodeg G A B w z : ℚ) =
        (dAB G A B w : ℚ) * ∑ z ∈ C, (cCodeg G A B w z : ℚ) := fun w _ => (Finset.mul_sum _ _ _).symm
    rw [Finset.sum_congr rfl hw_pull, Finset.mul_sum]
    have hterm : ∀ w ∈ C, 2 * ((dAB G A B w : ℚ) * ∑ z ∈ C, (cCodeg G A B w z : ℚ)) =
        (∑ a ∈ A, if G.Adj w a then 2 * ((d1 G col w : ℚ) + (d2 G col w : ℚ)) * (d2 G col a : ℚ) else 0) +
        (∑ b ∈ B, if G.Adj b w then 2 * ((d1 G col w : ℚ) + (d2 G col w : ℚ)) * (d1 G col b : ℚ) else 0) := by
      intro w hw
      rw [hc_sum_w w hw, dAB_cls_eq G col hw]
      push_cast
      simp only [mul_add, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun a _ => by by_cases h : G.Adj w a <;> simp [h]; ring
      · refine Finset.sum_congr rfl fun b _ => by by_cases h : G.Adj b w <;> simp [h]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    congr 1
    · unfold dirPair
      rw [Finset.sum_filter, Finset.sum_product]
    · rw [Finset.sum_comm]
      unfold dirPair
      rw [Finset.sum_filter, Finset.sum_product, (fin3_step i).2.1]
  rw [hp1_sum, hsub1, hsub2, hc_double]
  have hf1 : ∑ p ∈ dirPair G col i, ((d1 G col p.1 : ℚ) + (d2 G col p.1 : ℚ)) * (2 * (d2 G col p.2 : ℚ) - (d1 G col p.2 : ℚ)) =
      (∑ p ∈ dirPair G col i, 2 * ((d1 G col p.1 : ℚ) + (d2 G col p.1 : ℚ)) * (d2 G col p.2 : ℚ)) -
      (∑ p ∈ dirPair G col i, ((d1 G col p.1 : ℚ) + (d2 G col p.1 : ℚ)) * (d1 G col p.2 : ℚ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => by ring
  have hf2 : ∑ p ∈ dirPair G col (i + 2), ((d1 G col p.2 : ℚ) + (d2 G col p.2 : ℚ)) * (2 * (d1 G col p.1 : ℚ) - (d2 G col p.1 : ℚ)) =
      (∑ p ∈ dirPair G col (i + 2), 2 * ((d1 G col p.2 : ℚ) + (d2 G col p.2 : ℚ)) * (d1 G col p.1 : ℚ)) -
      (∑ p ∈ dirPair G col (i + 2), ((d1 G col p.2 : ℚ) + (d2 G col p.2 : ℚ)) * (d2 G col p.1 : ℚ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => by ring
  rw [hf1, hf2]
  ring

lemma cs_pair_rat {x0 x1 y0 z0 y1 z1 : ℚ}
    (hy0 : 0 ≤ y0) (hz0 : 0 ≤ z0) (hy1 : 0 ≤ y1) (hz1 : 0 ≤ z1)
    (h0 : x0 ^ 2 ≤ y0 * z0) (h1 : x1 ^ 2 ≤ y1 * z1) :
    2 * x0 * x1 ≤ y0 * z1 + y1 * z0 := by
  have hsq : (2 * x0 * x1) ^ 2 ≤ (y0 * z1 + y1 * z0) ^ 2 := by
    have hp1 : 4 * (x0 ^ 2 * x1 ^ 2) ≤ 4 * (y0 * z0) * (y1 * z1) := by
      have hyz0 : 0 ≤ y0 * z0 := mul_nonneg hy0 hz0
      nlinarith
    have hp2 : 4 * (y0 * z0) * (y1 * z1) ≤ (y0 * z1 + y1 * z0) ^ 2 := by
      nlinarith [sq_nonneg (y0 * z1 - y1 * z0)]
    linarith [show (2 * x0 * x1) ^ 2 = 4 * (x0 ^ 2 * x1 ^ 2) by ring]
  have hnonneg : 0 ≤ y0 * z1 + y1 * z0 := add_nonneg (mul_nonneg hy0 hz1) (mul_nonneg hy1 hz0)
  nlinarith

lemma three_term_cs_rat {x0 x1 x2 y0 y1 y2 z0 z1 z2 : ℚ}
    (hy0 : 0 ≤ y0) (hy1 : 0 ≤ y1) (hy2 : 0 ≤ y2)
    (hz0 : 0 ≤ z0) (hz1 : 0 ≤ z1) (hz2 : 0 ≤ z2)
    (h0 : x0 ^ 2 ≤ y0 * z0) (h1 : x1 ^ 2 ≤ y1 * z1) (h2 : x2 ^ 2 ≤ y2 * z2) :
    (x0 + x1 + x2) ^ 2 ≤ (y0 + y1 + y2) * (z0 + z1 + z2) := by
  have h01 := cs_pair_rat hy0 hz0 hy1 hz1 h0 h1
  have h02 := cs_pair_rat hy0 hz0 hy2 hz2 h0 h2
  have h12 := cs_pair_rat hy1 hz1 hy2 hz2 h1 h2
  nlinarith

lemma three_edge_lt_3m2 {V : Type} [Fintype V] (G : SimpleGraph V) (hG : G.CliqueFree 3)
    (col : V → Fin 3) (hcol : ∀ x y, G.Adj x y → col x ≠ col y)
    {m : ℕ} (hm : 0 < m) (hsz : ∀ k : Fin 3, (cls col k).card = m) :
    G.edgeFinset.card < 3 * m ^ 2 := by
  have hcard_le : ∀ i : Fin 3, (dirPair G col i).card ≤ m ^ 2 := by
    intro i
    calc (dirPair G col i).card ≤ (cls col i ×ˢ cls col (i + 1)).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ = (cls col i).card * (cls col (i + 1)).card := Finset.card_product _ _
      _ = m ^ 2 := by rw [hsz i, hsz (i + 1), sq]
  have hE_Q := edgeFinset_card_eq_sum_dirPair G col hcol
  have hE_eq : G.edgeFinset.card = ∑ i : Fin 3, (dirPair G col i).card := by
    exact_mod_cast hE_Q
  by_contra hge
  push Not at hge
  have h012 : G.edgeFinset.card =
      (dirPair G col 0).card + (dirPair G col 1).card + (dirPair G col 2).card := by
    rw [hE_eq, sum_fin3]
  have he0 := hcard_le 0
  have he1 := hcard_le 1
  have he2 := hcard_le 2
  have hfull0 : (dirPair G col 0).card = (cls col 0 ×ˢ cls col 1).card := by
    rw [Finset.card_product, hsz 0, hsz 1, ← sq]; omega
  have hfull1 : (dirPair G col 1).card = (cls col 1 ×ˢ cls col 2).card := by
    rw [Finset.card_product, hsz 1, hsz 2, ← sq]; omega
  have hfull2 : (dirPair G col 2).card = (cls col 2 ×ˢ cls col 0).card := by
    rw [Finset.card_product, hsz 2, hsz 0, ← sq]; omega
  have hdir0 : dirPair G col 0 = cls col 0 ×ˢ cls col 1 :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [hfull0])
  have hdir1 : dirPair G col 1 = cls col 1 ×ˢ cls col 2 := by
    have h12 : (1 : Fin 3) + 1 = 2 := rfl
    exact Finset.eq_of_subset_of_card_le (by unfold dirPair; rw [h12]; exact Finset.filter_subset _ _)
      (by rw [hfull1])
  have hdir2 : dirPair G col 2 = cls col 2 ×ˢ cls col 0 := by
    have h20 : (2 : Fin 3) + 1 = 0 := rfl
    exact Finset.eq_of_subset_of_card_le (by unfold dirPair; rw [h20]; exact Finset.filter_subset _ _)
      (by rw [hfull2])
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (by rw [hsz 0]; exact hm)
  obtain ⟨b, hb⟩ := Finset.card_pos.1 (by rw [hsz 1]; exact hm)
  obtain ⟨c, hc⟩ := Finset.card_pos.1 (by rw [hsz 2]; exact hm)
  have hp0 : (a, b) ∈ dirPair G col 0 := by rw [hdir0]; exact Finset.mem_product.2 ⟨ha, hb⟩
  have hp1 : (b, c) ∈ dirPair G col 1 := by rw [hdir1]; exact Finset.mem_product.2 ⟨hb, hc⟩
  have hp2 : (c, a) ∈ dirPair G col 2 := by rw [hdir2]; exact Finset.mem_product.2 ⟨hc, ha⟩
  have hab : G.Adj a b := (Finset.mem_filter.1 hp0).2
  have hbc : G.Adj b c := (Finset.mem_filter.1 hp1).2
  have hca : G.Adj c a := (Finset.mem_filter.1 hp2).2
  exact tri hG hab hca.symm hbc

lemma three_class_dsym_sum_bound {V : Type} [Fintype V] (G : SimpleGraph V) (hG : G.CliqueFree 3)
    (col : V → Fin 3) (hcol : ∀ x y, G.Adj x y → col x ≠ col y)
    {m : ℕ} (hm : 0 < m) (hsz : ∀ k : Fin 3, (cls col k).card = m)
    {K : ℚ} (hcut : ∀ i : Fin 3, ∀ w ∈ cls col i,
      K < (nsVal G (cls col (i + 1)) (cls col (i + 2)) (cls col i) w : ℚ))
    (hE_pos : 0 < G.edgeFinset.card) (a : ℚ) :
    2 * (G.edgeFinset.card : ℚ) * K <
      (2 / 3 : ℚ) * (G.edgeFinset.card : ℚ) ^ 2 +
        (∑ i : Fin 3, ∑ p ∈ dirPair G col i,
          (((d1 G col p.1 : ℚ) + (d2 G col p.1 : ℚ)) * (2 * (d2 G col p.2 : ℚ) - (d1 G col p.2 : ℚ)) +
           ((d1 G col p.2 : ℚ) + (d2 G col p.2 : ℚ)) * (2 * (d1 G col p.1 : ℚ) - (d2 G col p.1 : ℚ)))) +
        (a ^ 2 / 2) * (m : ℚ) ^ 2 * (3 * (m : ℚ) ^ 2 - (G.edgeFinset.card : ℚ)) -
        4 * a * (m : ℚ) * ∑ x : V, (d1 G col x : ℚ) * (d2 G col x : ℚ) := by
  have hdAB_tot : ∑ i : Fin 3, ∑ w ∈ cls col i, (dAB G (cls col (i + 1)) (cls col (i + 2)) w : ℚ) =
      2 * (G.edgeFinset.card : ℚ) := by
    have hstep : ∀ i : Fin 3, ∑ w ∈ cls col i, (dAB G (cls col (i + 1)) (cls col (i + 2)) w : ℚ) =
        ∑ w ∈ cls col i, ((d1 G col w : ℚ) + (d2 G col w : ℚ)) := by
      intro i
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [dAB_cls_eq G col hw]; push_cast; rfl
    rw [Finset.sum_congr rfl (fun i _ => hstep i)]
    rw [Finset.sum_congr rfl (fun i _ => Finset.sum_add_distrib), Finset.sum_add_distrib,
        ← sum_univ_eq_sum_fin3_cls col (fun x => (d1 G col x : ℚ)),
        ← sum_univ_eq_sum_fin3_cls col (fun x => (d2 G col x : ℚ)),
        sum_d1_eq_E G col hcol, sum_d2_eq_E G col hcol]
    ring
  have hlhs : 2 * (G.edgeFinset.card : ℚ) * K <
      ∑ i : Fin 3, ∑ w ∈ cls col i,
        (dAB G (cls col (i + 1)) (cls col (i + 2)) w : ℚ) *
          (nsVal G (cls col (i + 1)) (cls col (i + 2)) (cls col i) w : ℚ) := by
    have hpos_sum : (0 : ℚ) < ∑ i : Fin 3, ∑ w ∈ cls col i, (dAB G (cls col (i + 1)) (cls col (i + 2)) w : ℚ) := by
      rw [hdAB_tot]; positivity
    have h_ex : ∃ i ∈ (univ : Finset (Fin 3)), ∃ w ∈ cls col i,
        0 < (dAB G (cls col (i + 1)) (cls col (i + 2)) w : ℚ) := by
      by_contra hnone
      push Not at hnone
      have hzero : ∑ i : Fin 3, ∑ w ∈ cls col i, (dAB G (cls col (i + 1)) (cls col (i + 2)) w : ℚ) ≤ 0 :=
        Finset.sum_nonpos fun i hi => Finset.sum_nonpos fun w hw => by
          have := hnone i hi w hw; linarith
      linarith
    obtain ⟨i0, hi0, w0, hw0, hdw0⟩ := h_ex
    have hstrict_i0 : ∑ w ∈ cls col i0, (dAB G (cls col (i0 + 1)) (cls col (i0 + 2)) w : ℚ) * K <
        ∑ w ∈ cls col i0, (dAB G (cls col (i0 + 1)) (cls col (i0 + 2)) w : ℚ) *
          (nsVal G (cls col (i0 + 1)) (cls col (i0 + 2)) (cls col i0) w : ℚ) := by
      refine Finset.sum_lt_sum (fun w hw => mul_le_mul_of_nonneg_left (le_of_lt (hcut i0 w hw)) (Nat.cast_nonneg _)) ?_
      exact ⟨w0, hw0, mul_lt_mul_of_pos_left (hcut i0 w0 hw0) hdw0⟩
    have hlt_all : ∑ i : Fin 3, ∑ w ∈ cls col i, (dAB G (cls col (i + 1)) (cls col (i + 2)) w : ℚ) * K <
        ∑ i : Fin 3, ∑ w ∈ cls col i, (dAB G (cls col (i + 1)) (cls col (i + 2)) w : ℚ) *
          (nsVal G (cls col (i + 1)) (cls col (i + 2)) (cls col i) w : ℚ) :=
      Finset.sum_lt_sum (fun i _ => Finset.sum_le_sum fun w hw =>
          mul_le_mul_of_nonneg_left (le_of_lt (hcut i w hw)) (Nat.cast_nonneg _))
        ⟨i0, hi0, hstrict_i0⟩
    have hK_eq : ∑ i : Fin 3, ∑ w ∈ cls col i, (dAB G (cls col (i + 1)) (cls col (i + 2)) w : ℚ) * K =
        2 * (G.edgeFinset.card : ℚ) * K := by
      simp_rw [← Finset.sum_mul]
      rw [hdAB_tot]
    linarith
  have hdsym_sum : ∑ i : Fin 3, ∑ w ∈ cls col i,
      (dAB G (cls col (i + 1)) (cls col (i + 2)) w : ℚ) *
        (nsVal G (cls col (i + 1)) (cls col (i + 2)) (cls col i) w : ℚ) ≤
      (∑ i : Fin 3, ((dirPair G col (i + 1)).card : ℚ) * ∑ w ∈ cls col i, (dAB G (cls col (i + 1)) (cls col (i + 2)) w : ℚ)) +
      (∑ i : Fin 3, ∑ p ∈ dirPair G col i,
        (((d1 G col p.1 : ℚ) + (d2 G col p.1 : ℚ)) * (2 * (d2 G col p.2 : ℚ) - (d1 G col p.2 : ℚ)) +
         ((d1 G col p.2 : ℚ) + (d2 G col p.2 : ℚ)) * (2 * (d1 G col p.1 : ℚ) - (d2 G col p.1 : ℚ)))) -
      2 * ∑ i : Fin 3, ∑ w ∈ cls col i, ∑ z ∈ cls col i,
        (cCodeg G (cls col (i + 1)) (cls col (i + 2)) w z : ℚ) ^ 2 := by
    have hper : ∀ i : Fin 3,
        ∑ w ∈ cls col i, (dAB G (cls col (i + 1)) (cls col (i + 2)) w : ℚ) *
          (nsVal G (cls col (i + 1)) (cls col (i + 2)) (cls col i) w : ℚ) ≤
        ((dirPair G col (i + 1)).card : ℚ) * ∑ w ∈ cls col i, (dAB G (cls col (i + 1)) (cls col (i + 2)) w : ℚ) +
        (∑ p ∈ dirPair G col i, ((d1 G col p.1 : ℚ) + (d2 G col p.1 : ℚ)) * (2 * (d2 G col p.2 : ℚ) - (d1 G col p.2 : ℚ))) +
        (∑ p ∈ dirPair G col (i + 2), ((d1 G col p.2 : ℚ) + (d2 G col p.2 : ℚ)) * (2 * (d1 G col p.1 : ℚ) - (d2 G col p.1 : ℚ))) -
        2 * ∑ w ∈ cls col i, ∑ z ∈ cls col i, (cCodeg G (cls col (i + 1)) (cls col (i + 2)) w z : ℚ) ^ 2 := by
      intro i
      have h1 := dsym_class_sum_bound G (cls col (i + 1)) (cls col (i + 2)) (cls col i)
      have h2 := p1Val_plus_cCodeg_class_eq G hG col hcol i
      linarith
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin 3))) => hper i
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum ⊢
    have hc1 : ∀ f : Fin 3 → ℚ, ∑ i : Fin 3, f (i + 2) = ∑ i : Fin 3, f i := by
      intro f
      rw [sum_fin3 (fun i => f (i + 2)), sum_fin3 f]
      have ha : (0 : Fin 3) + 2 = 2 := rfl
      have hb : (1 : Fin 3) + 2 = 0 := rfl
      have hc : (2 : Fin 3) + 2 = 1 := rfl
      rw [ha, hb, hc]; ring
    have hc2 : ∑ i : Fin 3, ∑ p ∈ dirPair G col (i + 2),
        ((d1 G col p.2 : ℚ) + (d2 G col p.2 : ℚ)) * (2 * (d1 G col p.1 : ℚ) - (d2 G col p.1 : ℚ)) =
        ∑ i : Fin 3, ∑ p ∈ dirPair G col i,
          ((d1 G col p.2 : ℚ) + (d2 G col p.2 : ℚ)) * (2 * (d1 G col p.1 : ℚ) - (d2 G col p.1 : ℚ)) :=
      hc1 (fun j => ∑ p ∈ dirPair G col j,
        ((d1 G col p.2 : ℚ) + (d2 G col p.2 : ℚ)) * (2 * (d1 G col p.1 : ℚ) - (d2 G col p.1 : ℚ)))
    rw [hc2] at hsum
    linarith [Finset.sum_add_distrib (s := (univ : Finset (Fin 3)))
      (f := fun i => ∑ p ∈ dirPair G col i, ((d1 G col p.1 : ℚ) + (d2 G col p.1 : ℚ)) * (2 * (d2 G col p.2 : ℚ) - (d1 G col p.2 : ℚ)))
      (g := fun i => ∑ p ∈ dirPair G col i, ((d1 G col p.2 : ℚ) + (d2 G col p.2 : ℚ)) * (2 * (d1 G col p.1 : ℚ) - (d2 G col p.1 : ℚ)))]
  have hconst_le : ∑ i : Fin 3, ((dirPair G col (i + 1)).card : ℚ) *
      ∑ w ∈ cls col i, (dAB G (cls col (i + 1)) (cls col (i + 2)) w : ℚ) ≤
      (2 / 3 : ℚ) * (G.edgeFinset.card : ℚ) ^ 2 := by
    have hi_eq : ∀ i : Fin 3, ∑ w ∈ cls col i, (dAB G (cls col (i + 1)) (cls col (i + 2)) w : ℚ) =
        ((dirPair G col i).card : ℚ) + ((dirPair G col (i + 2)).card : ℚ) := by
      intro i
      have h1 : ∀ w ∈ cls col i, (dAB G (cls col (i + 1)) (cls col (i + 2)) w : ℚ) =
          (d1 G col w : ℚ) + (d2 G col w : ℚ) := by
        intro w hw; rw [dAB_cls_eq G col hw]; push_cast; rfl
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
      have ha : ((dirPair G col i).card : ℚ) = ∑ w ∈ cls col i, (d1 G col w : ℚ) := by
        simpa using sum_dirPair_fst G col i (fun _ => (1 : ℚ))
      have hb : ((dirPair G col (i + 2)).card : ℚ) = ∑ w ∈ cls col i, (d2 G col w : ℚ) := by
        have h := sum_dirPair_snd G col (i + 2) (fun _ => (1 : ℚ))
        rw [(fin3_step i).2.1] at h
        simpa using h
      rw [ha, hb]
    rw [Finset.sum_congr rfl (fun i _ => by rw [hi_eq i]), sum_fin3]
    have h01 : (0 : Fin 3) + 1 = 1 := rfl
    have h11 : (1 : Fin 3) + 1 = 2 := rfl
    have h21 : (2 : Fin 3) + 1 = 0 := rfl
    have h02 : (0 : Fin 3) + 2 = 2 := rfl
    have h12 : (1 : Fin 3) + 2 = 0 := rfl
    have h22 : (2 : Fin 3) + 2 = 1 := rfl
    have hE_eq : (G.edgeFinset.card : ℚ) =
        ((dirPair G col 0).card : ℚ) + ((dirPair G col 1).card : ℚ) + ((dirPair G col 2).card : ℚ) := by
      rw [edgeFinset_card_eq_sum_dirPair G col hcol, sum_fin3]
    rw [h01, h11, h21, h02, h12, h22, hE_eq]
    nlinarith [sq_nonneg (((dirPair G col 0).card : ℚ) - ((dirPair G col 1).card : ℚ)),
               sq_nonneg (((dirPair G col 1).card : ℚ) - ((dirPair G col 2).card : ℚ)),
               sq_nonneg (((dirPair G col 2).card : ℚ) - ((dirPair G col 0).card : ℚ))]
  let S_i (i : Fin 3) : ℚ := ∑ z ∈ cls col i, (d1 G col z : ℚ) * (d2 G col z : ℚ)
  let T_i (i : Fin 3) : ℚ := ∑ w ∈ cls col i, ∑ z ∈ cls col i,
    (cCodeg G (cls col (i + 1)) (cls col (i + 2)) w z : ℚ) ^ 2
  have hS_sum : S_i 0 + S_i 1 + S_i 2 = ∑ x : V, (d1 G col x : ℚ) * (d2 G col x : ℚ) := by
    rw [sum_univ_eq_sum_fin3_cls col (fun x => (d1 G col x : ℚ) * (d2 G col x : ℚ)), sum_fin3]
  have hcodeg_i : ∀ i : Fin 3, (2 * S_i i) ^ 2 ≤
      ((m : ℚ) ^ 2 - ((dirPair G col (i + 1)).card : ℚ)) * T_i i := by
    intro i
    have hAB := cls_disjoint col (fin3_distinct i).2.2
    have hl2 := codeg_l2_lower_bound G hG (cls col (i + 1)) (cls col (i + 2)) (cls col i) hAB
    have hAB_card : ((cls col (i + 1)).card * (cls col (i + 2)).card -
        eABVal G (cls col (i + 1)) (cls col (i + 2)) : ℕ) =
        m ^ 2 - (dirPair G col (i + 1)).card := by
      rw [hsz (i + 1), hsz (i + 2), ← sq]
      unfold eABVal dirPair
      rw [(fin3_step i).1]
    have hS_eq : (∑ z ∈ cls col i, (dPart G (cls col (i + 1)) z : ℚ) * (dPart G (cls col (i + 2)) z : ℚ)) = S_i i := by
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [dPart_cls_eq_d1 G col hz, dPart_cls_eq_d2 G col hz]
    have hl2_Q : 4 * (S_i i) ^ 2 ≤ ((m : ℚ) ^ 2 - ((dirPair G col (i + 1)).card : ℚ)) * T_i i := by
      have hcast : 4 * (∑ z ∈ cls col i, (dPart G (cls col (i + 1)) z : ℚ) * (dPart G (cls col (i + 2)) z : ℚ)) ^ 2 ≤
          (((cls col (i + 1)).card * (cls col (i + 2)).card - eABVal G (cls col (i + 1)) (cls col (i + 2)) : ℕ) : ℚ) *
            T_i i := by
        dsimp only [T_i]
        exact_mod_cast hl2
      rw [hS_eq, hAB_card] at hcast
      have hle' : (dirPair G col (i + 1)).card ≤ m ^ 2 := by
        unfold dirPair
        calc (((cls col (i + 1)) ×ˢ (cls col (i + 1 + 1))).filter (fun p => G.Adj p.1 p.2)).card
            ≤ (cls col (i + 1) ×ˢ cls col (i + 1 + 1)).card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = m ^ 2 := by rw [Finset.card_product, hsz (i + 1), hsz (i + 1 + 1), sq]
      rw [Nat.cast_sub hle', Nat.cast_pow] at hcast
      exact hcast
    linarith
  have hy_nonneg : ∀ i : Fin 3, 0 ≤ (m : ℚ) ^ 2 - ((dirPair G col (i + 1)).card : ℚ) := by
    intro i
    have hle' : (dirPair G col (i + 1)).card ≤ m ^ 2 := by
      calc (dirPair G col (i + 1)).card
          ≤ (cls col (i + 1) ×ˢ cls col (i + 1 + 1)).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = m ^ 2 := by rw [Finset.card_product, hsz (i + 1), hsz (i + 1 + 1), sq]
    have : ((dirPair G col (i + 1)).card : ℚ) ≤ (m : ℚ) ^ 2 := by exact_mod_cast hle'
    linarith
  have hz_nonneg : ∀ i : Fin 3, 0 ≤ T_i i := fun i =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcs_tot := three_term_cs_rat (hy_nonneg 0) (hy_nonneg 1) (hy_nonneg 2)
    (hz_nonneg 0) (hz_nonneg 1) (hz_nonneg 2) (hcodeg_i 0) (hcodeg_i 1) (hcodeg_i 2)
  have hE_eq3 : (G.edgeFinset.card : ℚ) =
      ((dirPair G col 1).card : ℚ) + ((dirPair G col 2).card : ℚ) + ((dirPair G col 0).card : ℚ) := by
    rw [edgeFinset_card_eq_sum_dirPair G col hcol, sum_fin3]
    ring
  have h01 : (0 : Fin 3) + 1 = 1 := rfl
  have h11 : (1 : Fin 3) + 1 = 2 := rfl
  have h21 : (2 : Fin 3) + 1 = 0 := rfl
  have hy_sum : ((m : ℚ) ^ 2 - ((dirPair G col (0 + 1)).card : ℚ)) +
      ((m : ℚ) ^ 2 - ((dirPair G col (1 + 1)).card : ℚ)) +
      ((m : ℚ) ^ 2 - ((dirPair G col (2 + 1)).card : ℚ)) = 3 * (m : ℚ) ^ 2 - (G.edgeFinset.card : ℚ) := by
    rw [h01, h11, h21, hE_eq3]; ring
  have hz_sum : T_i 0 + T_i 1 + T_i 2 = ∑ i : Fin 3, ∑ w ∈ cls col i, ∑ z ∈ cls col i,
      (cCodeg G (cls col (i + 1)) (cls col (i + 2)) w z : ℚ) ^ 2 := by
    rw [sum_fin3]
  rw [hy_sum, hz_sum] at hcs_tot
  have hlt_3m2 : (G.edgeFinset.card : ℚ) < 3 * (m : ℚ) ^ 2 := by
    exact_mod_cast three_edge_lt_3m2 G hG col hcol hm hsz
  have hpos_3m2 : 0 < 3 * (m : ℚ) ^ 2 - (G.edgeFinset.card : ℚ) := by linarith
  set S_tot : ℚ := ∑ x : V, (d1 G col x : ℚ) * (d2 G col x : ℚ)
  set T_tot : ℚ := ∑ i : Fin 3, ∑ w ∈ cls col i, ∑ z ∈ cls col i,
    (cCodeg G (cls col (i + 1)) (cls col (i + 2)) w z : ℚ) ^ 2
  have h8S2 : 8 * S_tot ^ 2 ≤ (3 * (m : ℚ) ^ 2 - (G.edgeFinset.card : ℚ)) * (2 * T_tot) := by
    have h4 : 4 * S_tot ^ 2 ≤ (3 * (m : ℚ) ^ 2 - (G.edgeFinset.card : ℚ)) * T_tot := by
      have : (2 * S_i 0 + 2 * S_i 1 + 2 * S_i 2) ^ 2 = 4 * S_tot ^ 2 := by
        rw [← hS_sum]; ring
      linarith
    linarith
  have hT_bound : 4 * a * (m : ℚ) * S_tot - (a ^ 2 / 2) * (m : ℚ) ^ 2 * (3 * (m : ℚ) ^ 2 - (G.edgeFinset.card : ℚ)) ≤
      2 * T_tot := by
    have hsq_a : 0 ≤ (4 * S_tot - a * (m : ℚ) * (3 * (m : ℚ) ^ 2 - (G.edgeFinset.card : ℚ))) ^ 2 := sq_nonneg _
    have hmul : (3 * (m : ℚ) ^ 2 - (G.edgeFinset.card : ℚ)) *
        (4 * a * (m : ℚ) * S_tot - (a ^ 2 / 2) * (m : ℚ) ^ 2 * (3 * (m : ℚ) ^ 2 - (G.edgeFinset.card : ℚ))) ≤
        (3 * (m : ℚ) ^ 2 - (G.edgeFinset.card : ℚ)) * (2 * T_tot) := by
      have h1 : 2 * (3 * (m : ℚ) ^ 2 - (G.edgeFinset.card : ℚ)) *
          (4 * a * (m : ℚ) * S_tot - (a ^ 2 / 2) * (m : ℚ) ^ 2 * (3 * (m : ℚ) ^ 2 - (G.edgeFinset.card : ℚ))) ≤
          16 * S_tot ^ 2 := by linarith
      linarith
    exact le_of_mul_le_mul_left hmul hpos_3m2
  linarith

/-! ## Section 3: Piecewise quadratic edge bound H_alpha and imbalance linearization -/

noncomputable def H_rat (α x : ℚ) : ℚ :=
  if x ≤ 1 / 2 then 2 * x ^ 2 else 2 * (1 - x) * (3 * x - 1) + α * (2 * x - 1) ^ 2

lemma edge_quad_bound {α β : ℚ} (hα : 0 < α) (hβ : 8 ≤ β) (hrel : α * (β + 8) = 50)
    (u v p qf : ℚ) :
    10 * (v - u) * (p - qf) + 16 * p * qf ≤ α * (u - v) ^ 2 + β * (p ^ 2 + qf ^ 2) := by
  have hsos : 0 ≤ (α * (u - v) + 5 * (p - qf)) ^ 2 + α * (β / 2 - 4) * (p + qf) ^ 2 := by
    have h1 : 0 ≤ β / 2 - 4 := by linarith
    positivity
  have hmul : α * (α * (u - v) ^ 2 + β * (p ^ 2 + qf ^ 2) - (10 * (v - u) * (p - qf) + 16 * p * qf)) =
      (α * (u - v) + 5 * (p - qf)) ^ 2 + α * (β / 2 - 4) * (p + qf) ^ 2 := by
    have hdiff : α * (α * (u - v) ^ 2 + β * (p ^ 2 + qf ^ 2) - (10 * (v - u) * (p - qf) + 16 * p * qf)) -
        ((α * (u - v) + 5 * (p - qf)) ^ 2 + α * (β / 2 - 4) * (p + qf) ^ 2) =
        (α * (β + 8) - 50) / 2 * (p - qf) ^ 2 := by ring
    rw [hrel] at hdiff
    linarith
  have hnonneg : 0 ≤ α * (α * (u - v) ^ 2 + β * (p ^ 2 + qf ^ 2) - (10 * (v - u) * (p - qf) + 16 * p * qf)) := by
    rw [hmul]; exact hsos
  have hres := nonneg_of_mul_nonneg_right hnonneg hα
  linarith

lemma edge_H_alpha_bound {α u v : ℚ} (hα2 : α ≤ 2) (huv : u + v ≤ 1) :
    4 * u * v + α * (u - v) ^ 2 ≤ H_rat α u + H_rat α v := by
  by_cases hu : u ≤ 1 / 2 <;> by_cases hv : v ≤ 1 / 2
  · simp only [H_rat, hu, ↓reduceIte, hv]
    have : 2 * u ^ 2 + 2 * v ^ 2 - (4 * u * v + α * (u - v) ^ 2) = (2 - α) * (u - v) ^ 2 := by ring
    nlinarith [sq_nonneg (u - v)]
  · simp only [H_rat, hu, ↓reduceIte, hv]
    have hv' : 1 / 2 < v := lt_of_not_ge hv
    have hid : 2 * u ^ 2 + (2 * (1 - v) * (3 * v - 1) + α * (2 * v - 1) ^ 2) -
        (4 * u * v + α * (u - v) ^ 2) = (2 - α) * (1 - u - v) * (3 * v - 1 - u) := by ring
    have h1 : 0 ≤ 2 - α := by linarith
    have h2 : 0 ≤ 1 - u - v := by linarith
    have h3 : 0 ≤ 3 * v - 1 - u := by linarith
    nlinarith [mul_nonneg (mul_nonneg h1 h2) h3]
  · simp only [H_rat, hu, ↓reduceIte, hv]
    have hu' : 1 / 2 < u := lt_of_not_ge hu
    have hid : (2 * (1 - u) * (3 * u - 1) + α * (2 * u - 1) ^ 2) + 2 * v ^ 2 -
        (4 * u * v + α * (u - v) ^ 2) = (2 - α) * (1 - u - v) * (3 * u - 1 - v) := by ring
    have h1 : 0 ≤ 2 - α := by linarith
    have h2 : 0 ≤ 1 - u - v := by linarith
    have h3 : 0 ≤ 3 * u - 1 - v := by linarith
    nlinarith [mul_nonneg (mul_nonneg h1 h2) h3]
  · exfalso
    linarith

lemma vertex_edge_H_sum {V : Type} [Fintype V] (G : SimpleGraph V) (col : V → Fin 3)
    {m : ℕ} (hm : 0 < m) (α β : ℚ) :
    (m : ℚ) ^ 2 * (∑ i : Fin 3, ∑ p ∈ dirPair G col i,
      (H_rat α ((d2 G col p.1 : ℚ) / m) + H_rat α ((d1 G col p.2 : ℚ) / m) +
       β * ((((d1 G col p.1 : ℚ) - (d2 G col p.1 : ℚ)) / (2 * m)) ^ 2 +
            (((d2 G col p.2 : ℚ) - (d1 G col p.2 : ℚ)) / (2 * m)) ^ 2))) =
    (m : ℚ) ^ 3 * ∑ x : V,
      let l := (d1 G col x : ℚ) / m
      let r := (d2 G col x : ℚ) / m
      let h := (l + r) / 2
      let px := (l - r) / 2
      (l * H_rat α r + r * H_rat α l + 2 * β * h * px ^ 2) := by
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have hterm : ∀ i : Fin 3, ∑ p ∈ dirPair G col i,
      (m : ℚ) ^ 2 * (H_rat α ((d2 G col p.1 : ℚ) / m) + H_rat α ((d1 G col p.2 : ℚ) / m) +
       β * ((((d1 G col p.1 : ℚ) - (d2 G col p.1 : ℚ)) / (2 * m)) ^ 2 +
            (((d2 G col p.2 : ℚ) - (d1 G col p.2 : ℚ)) / (2 * m)) ^ 2)) =
      (∑ x ∈ cls col i, (d1 G col x : ℚ) * (m : ℚ) ^ 2 *
        (H_rat α ((d2 G col x : ℚ) / m) + β * (((d1 G col x : ℚ) - (d2 G col x : ℚ)) / (2 * m)) ^ 2)) +
      (∑ y ∈ cls col (i + 1), (d2 G col y : ℚ) * (m : ℚ) ^ 2 *
        (H_rat α ((d1 G col y : ℚ) / m) + β * (((d1 G col y : ℚ) - (d2 G col y : ℚ)) / (2 * m)) ^ 2)) := by
    intro i
    have hsplit : ∀ p ∈ dirPair G col i,
        (m : ℚ) ^ 2 * (H_rat α ((d2 G col p.1 : ℚ) / m) + H_rat α ((d1 G col p.2 : ℚ) / m) +
          β * ((((d1 G col p.1 : ℚ) - (d2 G col p.1 : ℚ)) / (2 * m)) ^ 2 +
               (((d2 G col p.2 : ℚ) - (d1 G col p.2 : ℚ)) / (2 * m)) ^ 2)) =
        (m : ℚ) ^ 2 * (H_rat α ((d2 G col p.1 : ℚ) / m) +
          β * (((d1 G col p.1 : ℚ) - (d2 G col p.1 : ℚ)) / (2 * m)) ^ 2) +
        (m : ℚ) ^ 2 * (H_rat α ((d1 G col p.2 : ℚ) / m) +
          β * (((d1 G col p.2 : ℚ) - (d2 G col p.2 : ℚ)) / (2 * m)) ^ 2) := by
      intro p _; ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib,
        sum_dirPair_fst G col i (fun x => (m : ℚ) ^ 2 * (H_rat α ((d2 G col x : ℚ) / m) +
          β * (((d1 G col x : ℚ) - (d2 G col x : ℚ)) / (2 * m)) ^ 2)),
        sum_dirPair_snd G col i (fun y => (m : ℚ) ^ 2 * (H_rat α ((d1 G col y : ℚ) / m) +
          β * (((d1 G col y : ℚ) - (d2 G col y : ℚ)) / (2 * m)) ^ 2))]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by ring
  rw [Finset.mul_sum, Finset.sum_congr rfl (fun i _ => by rw [Finset.mul_sum, hterm i])]
  rw [Finset.sum_add_distrib (s := univ) (f := fun i : Fin 3 =>
    ∑ x ∈ cls col i, (d1 G col x : ℚ) * (m : ℚ) ^ 2 *
      (H_rat α ((d2 G col x : ℚ) / m) + β * (((d1 G col x : ℚ) - (d2 G col x : ℚ)) / (2 * m)) ^ 2))]
  have hshift : ∑ i : Fin 3, ∑ y ∈ cls col (i + 1), (d2 G col y : ℚ) * (m : ℚ) ^ 2 *
      (H_rat α ((d1 G col y : ℚ) / m) + β * (((d1 G col y : ℚ) - (d2 G col y : ℚ)) / (2 * m)) ^ 2) =
      ∑ i : Fin 3, ∑ y ∈ cls col i, (d2 G col y : ℚ) * (m : ℚ) ^ 2 *
        (H_rat α ((d1 G col y : ℚ) / m) + β * (((d1 G col y : ℚ) - (d2 G col y : ℚ)) / (2 * m)) ^ 2) := by
    rw [sum_fin3 (fun i => ∑ y ∈ cls col (i + 1), (d2 G col y : ℚ) * (m : ℚ) ^ 2 *
          (H_rat α ((d1 G col y : ℚ) / m) + β * (((d1 G col y : ℚ) - (d2 G col y : ℚ)) / (2 * m)) ^ 2)),
        sum_fin3]
    have h01 : (0 : Fin 3) + 1 = 1 := rfl
    have h11 : (1 : Fin 3) + 1 = 2 := rfl
    have h21 : (2 : Fin 3) + 1 = 0 := rfl
    rw [h01, h11, h21]
    ring
  rw [hshift, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl (fun i _ => (Finset.sum_add_distrib).symm)]
  rw [← sum_univ_eq_sum_fin3_cls col (fun x =>
    (d1 G col x : ℚ) * (m : ℚ) ^ 2 *
      (H_rat α ((d2 G col x : ℚ) / m) + β * (((d1 G col x : ℚ) - (d2 G col x : ℚ)) / (2 * m)) ^ 2) +
    (d2 G col x : ℚ) * (m : ℚ) ^ 2 *
      (H_rat α ((d1 G col x : ℚ) / m) + β * (((d1 G col x : ℚ) - (d2 G col x : ℚ)) / (2 * m)) ^ 2))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  dsimp only
  field_simp [hm0]
  ring

/-! ## Section 4: Zero-imbalance varying-degree Leaf 3 theorem and margin -/

lemma zero_imbalance_edge_upper {V : Type} [Fintype V] (G : SimpleGraph V) (hG : G.CliqueFree 3)
    (col : V → Fin 3) (hcol : ∀ x y, G.Adj x y → col x ≠ col y)
    {m : ℕ} (hsz : ∀ k : Fin 3, (cls col k).card = m)
    (hbal : ∀ x : V, d1 G col x = d2 G col x) :
    2 * G.edgeFinset.card ≤ 3 * m ^ 2 := by
  by_cases hE0 : G.edgeFinset.card = 0
  · rw [hE0]; omega
  have hE_pos : (0 : ℚ) < G.edgeFinset.card := by exact_mod_cast Nat.pos_of_ne_zero hE0
  have hsum_deg_le : ∑ i : Fin 3, ∑ p ∈ dirPair G col i, ((d1 G col p.1 : ℚ) + (d1 G col p.2 : ℚ)) ≤
      (G.edgeFinset.card : ℚ) * (m : ℚ) := by
    have h1 : ∀ i : Fin 3, ∑ p ∈ dirPair G col i, ((d1 G col p.1 : ℚ) + (d1 G col p.2 : ℚ)) ≤
        ((dirPair G col i).card : ℚ) * (m : ℚ) := by
      intro i
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun p hp => ?_
      have hle := dirPair_deg_sum_le G hG col hsz hp
      rw [← hbal p.1] at hle
      exact_mod_cast hle
    have htot := Finset.sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin 3))) => h1 i
    rw [← Finset.sum_mul, ← edgeFinset_card_eq_sum_dirPair G col hcol] at htot
    exact htot
  have hlhs_eq : ∑ i : Fin 3, ∑ p ∈ dirPair G col i, ((d1 G col p.1 : ℚ) + (d1 G col p.2 : ℚ)) =
      2 * ∑ x : V, (d1 G col x : ℚ) ^ 2 := by
    have hsplit : ∀ i : Fin 3, ∑ p ∈ dirPair G col i, ((d1 G col p.1 : ℚ) + (d1 G col p.2 : ℚ)) =
        (∑ x ∈ cls col i, (d1 G col x : ℚ) ^ 2) + (∑ y ∈ cls col (i + 1), (d1 G col y : ℚ) ^ 2) := by
      intro i
      rw [Finset.sum_add_distrib, sum_dirPair_fst G col i (fun x => (d1 G col x : ℚ)),
          sum_dirPair_snd G col i (fun y => (d1 G col y : ℚ))]
      congr 1
      · refine Finset.sum_congr rfl fun x _ => by ring
      · refine Finset.sum_congr rfl fun y _ => by rw [← hbal y]; ring
    rw [Finset.sum_congr rfl (fun i _ => hsplit i), Finset.sum_add_distrib]
    have hshift : ∑ i : Fin 3, ∑ y ∈ cls col (i + 1), (d1 G col y : ℚ) ^ 2 =
        ∑ i : Fin 3, ∑ y ∈ cls col i, (d1 G col y : ℚ) ^ 2 := by
      rw [sum_fin3 (fun i => ∑ y ∈ cls col (i + 1), (d1 G col y : ℚ) ^ 2), sum_fin3]
      have h01 : (0 : Fin 3) + 1 = 1 := rfl
      have h11 : (1 : Fin 3) + 1 = 2 := rfl
      have h21 : (2 : Fin 3) + 1 = 0 := rfl
      rw [h01, h11, h21]; ring
    rw [hshift, ← sum_univ_eq_sum_fin3_cls col (fun x => (d1 G col x : ℚ) ^ 2)]
    ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset V) (fun _ => (1 : ℚ)) (fun x => (d1 G col x : ℚ))
  have hV_card : Fintype.card V = 3 * m := card_V_eq_3m col hsz
  have hE_sum : ∑ x : V, (1 : ℚ) * (d1 G col x : ℚ) = G.edgeFinset.card := by
    simp only [one_mul]; exact sum_d1_eq_E G col hcol
  have hV_Q : (∑ _x : V, (1 : ℚ) ^ 2) = 3 * (m : ℚ) := by
    simp [hV_card, Nat.cast_mul]
  rw [hE_sum, hV_Q] at hcs
  have hQ : 2 * (G.edgeFinset.card : ℚ) ^ 2 ≤ 3 * (m : ℚ) ^ 2 * (G.edgeFinset.card : ℚ) := by
    nlinarith
  have hQ2 : 2 * (G.edgeFinset.card : ℚ) ≤ 3 * (m : ℚ) ^ 2 := by
    nlinarith
  exact_mod_cast hQ2

lemma cert0_psi_bound {h : ℚ} (hh0 : 0 ≤ h) (_hh1 : h ≤ 1) :
    h * H_rat 0 h ≤ 2 * ((24 / 25 : ℚ) * h ^ 2 - (7 / 25 : ℚ) * h + 13 / 500) := by
  by_cases hh : h ≤ 1 / 2
  · simp only [H_rat, hh, ↓reduceIte]
    have hid : (24 / 25 : ℚ) * h ^ 2 - (7 / 25 : ℚ) * h + 13 / 500 - h ^ 3 =
        (51 / 100 - h) * (h - 9 / 40) ^ 2 + (1 / 8000 : ℚ) * h + 29 / 160000 := by ring
    have hsos : 0 ≤ (51 / 100 - h) * (h - 9 / 40) ^ 2 + (1 / 8000 : ℚ) * h + 29 / 160000 := by
      have : 0 ≤ 51 / 100 - h := by linarith
      positivity
    linarith
  · simp only [H_rat, hh, ↓reduceIte, zero_mul, add_zero]
    have hh' : 1 / 2 < h := lt_of_not_ge hh
    have hid : (24 / 25 : ℚ) * h ^ 2 - (7 / 25 : ℚ) * h + 13 / 500 - h * (1 - h) * (3 * h - 1) =
        (3 * h + 19 / 200) * (h - 209 / 400) ^ 2 + (41 / 160000 : ℚ) * h + 2061 / 32000000 := by ring
    have hsos : 0 ≤ (3 * h + 19 / 200) * (h - 209 / 400) ^ 2 + (41 / 160000 : ℚ) * h + 2061 / 32000000 := by
      have : 0 ≤ 3 * h + 19 / 200 := by linarith
      positivity
    linarith

theorem erdos23_of_3col_balanced_zero_imbalance_margin {n m : ℕ} {V : Type} [Fintype V]
    (hcard : Fintype.card V = 5 * n) (G : SimpleGraph V) (hG : G.CliqueFree 3)
    (col : V → Fin 3) (hcol : ∀ x y, G.Adj x y → col x ≠ col y)
    (hsz : ∀ i : Fin 3, ((univ : Finset V).filter (fun v => col v = i)).card = m)
    (hbal : ∀ x : V,
      ((univ : Finset V).filter (fun y => col y = col x + 1 ∧ G.Adj x y)).card =
      ((univ : Finset V).filter (fun y => col y = col x + 2 ∧ G.Adj x y)).card)
    (hE : 3 * n ^ 2 ≤ G.edgeFinset.card) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧ 4050 * (G.edgeFinset \ H.edgeFinset).card ≤ 3983 * n ^ 2 := by
  by_cases hn0 : n = 0
  · subst hn0
    have hV0 : Fintype.card V = 0 := by simpa using hcard
    have hE0 : G.edgeFinset = ∅ := by
      ext e; induction e using Sym2.ind with | _ u v =>
      exact False.elim (Fintype.card_eq_zero_iff.1 hV0 |>.false u)
    refine ⟨⊥, bot_le, ⟨Coloring.mk (fun _ => 0) (fun h => False.elim h)⟩, ?_⟩
    simp [hE0]
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  have hsz_cls : ∀ i : Fin 3, (cls col i).card = m := hsz
  have hm3 : 3 * m = 5 * n := by
    have hV_cls : Fintype.card V = 3 * m := card_V_eq_3m col hsz_cls
    omega
  have hm_pos : 0 < m := by omega
  have hbal_d : ∀ x : V, d1 G col x = d2 G col x := by
    intro x
    unfold d1 d2 cls
    simp only [Finset.filter_filter]
    exact hbal x
  have hE_pos : 0 < G.edgeFinset.card := lt_of_lt_of_le (by positivity) hE
  have hE_upper : 2 * G.edgeFinset.card ≤ 3 * m ^ 2 := zero_imbalance_edge_upper G hG col hcol hsz_cls hbal_d
  by_contra hnone
  push Not at hnone
  have hcut : ∀ i : Fin 3, ∀ w ∈ cls col i,
      (3983 * (n : ℚ) ^ 2 / 4050 : ℚ) <
        (nsVal G (cls col (i + 1)) (cls col (i + 2)) (cls col i) w : ℚ) := by
    intro i w _
    obtain ⟨H, hle, hbip, hns⟩ := ns_bipartite_le G hG (cls col (i + 1)) (cls col (i + 2)) (cls col i)
      (cls_disjoint col (fin3_distinct i).2.2)
      (cls_disjoint col (fin3_distinct i).1).symm
      (cls_disjoint col (fin3_distinct i).2.1).symm
      (by rw [← cls_union col i]; ext x; simp only [Finset.mem_union]; tauto)
      (cls_indep hcol (i + 1)) (cls_indep hcol (i + 2)) (cls_indep hcol i) w
    have hlt := hnone H hle hbip
    have hlt_ns : 3983 * n ^ 2 < 4050 * nsVal G (cls col (i + 1)) (cls col (i + 2)) (cls col i) w := by omega
    have hlt_Q : (3983 * (n : ℚ) ^ 2 : ℚ) < 4050 * (nsVal G (cls col (i + 1)) (cls col (i + 2)) (cls col i) w : ℚ) := by
      exact_mod_cast hlt_ns
    linarith
  have hdsym := three_class_dsym_sum_bound G hG col hcol hm_pos hsz_cls hcut hE_pos (24 / 25)
  have hedge_le : (∑ i : Fin 3, ∑ p ∈ dirPair G col i,
      (((d1 G col p.1 : ℚ) + (d2 G col p.1 : ℚ)) * (2 * (d2 G col p.2 : ℚ) - (d1 G col p.2 : ℚ)) +
       ((d1 G col p.2 : ℚ) + (d2 G col p.2 : ℚ)) * (2 * (d1 G col p.1 : ℚ) - (d2 G col p.1 : ℚ)))) ≤
      (m : ℚ) ^ 3 * ∑ x : V,
        2 * ((d1 G col x : ℚ) / m) * H_rat 0 ((d1 G col x : ℚ) / m) := by
    have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm_pos.ne'
    have hpt : ∀ i : Fin 3, ∀ p ∈ dirPair G col i,
        (((d1 G col p.1 : ℚ) + (d2 G col p.1 : ℚ)) * (2 * (d2 G col p.2 : ℚ) - (d1 G col p.2 : ℚ)) +
         ((d1 G col p.2 : ℚ) + (d2 G col p.2 : ℚ)) * (2 * (d1 G col p.1 : ℚ) - (d2 G col p.1 : ℚ))) ≤
        (m : ℚ) ^ 2 * (H_rat 0 ((d2 G col p.1 : ℚ) / m) + H_rat 0 ((d1 G col p.2 : ℚ) / m)) := by
      intro i p hp
      have hbal1 : (d2 G col p.1 : ℚ) = (d1 G col p.1 : ℚ) := by exact_mod_cast (hbal_d p.1).symm
      have hbal2 : (d1 G col p.2 : ℚ) = (d2 G col p.2 : ℚ) := by exact_mod_cast hbal_d p.2
      have hdeg := dirPair_deg_sum_le G hG col hsz_cls hp
      have huv : (d2 G col p.1 : ℚ) / m + (d1 G col p.2 : ℚ) / m ≤ 1 := by
        have h1 : (d2 G col p.1 : ℚ) + (d1 G col p.2 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hdeg
        have hmpos : (0 : ℚ) < m := Nat.cast_pos.2 hm_pos
        rw [← add_div, div_le_one hmpos]
        exact h1
      have hH := edge_H_alpha_bound (α := 0) (by norm_num) huv
      have hid1 : ((d1 G col p.1 : ℚ) + (d2 G col p.1 : ℚ)) * (2 * (d2 G col p.2 : ℚ) - (d1 G col p.2 : ℚ)) +
          ((d1 G col p.2 : ℚ) + (d2 G col p.2 : ℚ)) * (2 * (d1 G col p.1 : ℚ) - (d2 G col p.1 : ℚ)) =
          (m : ℚ) ^ 2 * (4 * ((d2 G col p.1 : ℚ) / m) * ((d1 G col p.2 : ℚ) / m) +
            0 * (((d2 G col p.1 : ℚ) / m) - ((d1 G col p.2 : ℚ) / m)) ^ 2) := by
        rw [hbal1, ← hbal2]
        field_simp [hm0]
        ring
      rw [hid1]
      exact mul_le_mul_of_nonneg_left hH (sq_nonneg _)
    have hsum_pt : (∑ i : Fin 3, ∑ p ∈ dirPair G col i,
        (((d1 G col p.1 : ℚ) + (d2 G col p.1 : ℚ)) * (2 * (d2 G col p.2 : ℚ) - (d1 G col p.2 : ℚ)) +
         ((d1 G col p.2 : ℚ) + (d2 G col p.2 : ℚ)) * (2 * (d1 G col p.1 : ℚ) - (d2 G col p.1 : ℚ)))) ≤
        (m : ℚ) ^ 2 * ∑ i : Fin 3, ∑ p ∈ dirPair G col i,
          (H_rat 0 ((d2 G col p.1 : ℚ) / m) + H_rat 0 ((d1 G col p.2 : ℚ) / m) +
           (0 : ℚ) * ((((d1 G col p.1 : ℚ) - (d2 G col p.1 : ℚ)) / (2 * m)) ^ 2 +
                (((d2 G col p.2 : ℚ) - (d1 G col p.2 : ℚ)) / (2 * m)) ^ 2)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      simpa using hpt i p hp
    have hve := vertex_edge_H_sum G col hm_pos 0 0
    rw [hve] at hsum_pt
    refine hsum_pt.trans_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    have hx : (d2 G col x : ℚ) = (d1 G col x : ℚ) := by exact_mod_cast (hbal_d x).symm
    dsimp only
    rw [hx]
    ring
  have hpsi_sum : (m : ℚ) ^ 3 * ∑ x : V, 2 * ((d1 G col x : ℚ) / m) * H_rat 0 ((d1 G col x : ℚ) / m) ≤
      (m : ℚ) ^ 3 * ∑ x : V, 4 * ((24 / 25 : ℚ) * ((d1 G col x : ℚ) / m) ^ 2 - (7 / 25 : ℚ) * ((d1 G col x : ℚ) / m) + 13 / 500) := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (pow_nonneg (Nat.cast_nonneg _) 3)
    have hx0 : 0 ≤ (d1 G col x : ℚ) / m := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hx1 : (d1 G col x : ℚ) / m ≤ 1 := by
      have hmpos : (0 : ℚ) < m := Nat.cast_pos.2 hm_pos
      have hd1_le : d1 G col x ≤ m := by
        calc d1 G col x = ((cls col (col x + 1)).filter (G.Adj x)).card := rfl
          _ ≤ (cls col (col x + 1)).card := Finset.card_filter_le _ _
          _ = m := hsz_cls _
      rw [div_le_one hmpos]
      exact_mod_cast hd1_le
    linarith [cert0_psi_bound hx0 hx1]
  have hpsi_eval : (m : ℚ) ^ 3 * ∑ x : V, 4 * ((24 / 25 : ℚ) * ((d1 G col x : ℚ) / m) ^ 2 - (7 / 25 : ℚ) * ((d1 G col x : ℚ) / m) + 13 / 500) =
      4 * (24 / 25 : ℚ) * (m : ℚ) * ∑ x : V, (d1 G col x : ℚ) * (d2 G col x : ℚ) -
      4 * (7 / 25 : ℚ) * (m : ℚ) ^ 2 * (G.edgeFinset.card : ℚ) +
      12 * (13 / 500 : ℚ) * (m : ℚ) ^ 4 := by
    have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm_pos.ne'
    have hV_card : (univ : Finset V).card = 3 * m := by
      rw [Finset.card_univ]
      exact card_V_eq_3m col hsz_cls
    have hx_id : ∀ x : V, (m : ℚ) ^ 3 * (4 * ((24 / 25 : ℚ) * ((d1 G col x : ℚ) / m) ^ 2 -
        (7 / 25 : ℚ) * ((d1 G col x : ℚ) / m) + 13 / 500)) =
        4 * (24 / 25 : ℚ) * (m : ℚ) * ((d1 G col x : ℚ) * (d2 G col x : ℚ)) -
        4 * (7 / 25 : ℚ) * (m : ℚ) ^ 2 * (d1 G col x : ℚ) +
        4 * (13 / 500 : ℚ) * (m : ℚ) ^ 3 := by
      intro x
      have hx : (d2 G col x : ℚ) = (d1 G col x : ℚ) := by exact_mod_cast (hbal_d x).symm
      rw [hx]
      field_simp [hm0]
    rw [Finset.mul_sum, Finset.sum_congr rfl (fun x _ => hx_id x)]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul, hV_card, sum_d1_eq_E G col hcol]
    push_cast
    ring
  have hRHS_bound : (2 / 3 : ℚ) * (G.edgeFinset.card : ℚ) ^ 2 +
      ((24 / 25 : ℚ) ^ 2 / 2) * (m : ℚ) ^ 2 * (3 * (m : ℚ) ^ 2 - (G.edgeFinset.card : ℚ)) -
      4 * (7 / 25 : ℚ) * (m : ℚ) ^ 2 * (G.edgeFinset.card : ℚ) +
      12 * (13 / 500 : ℚ) * (m : ℚ) ^ 4 ≤
      2 * (G.edgeFinset.card : ℚ) * (3983 * (n : ℚ) ^ 2 / 4050 : ℚ) := by
    have hm_Q : 3 * (m : ℚ) = 5 * (n : ℚ) := by exact_mod_cast hm3
    have hn_eq : (n : ℚ) ^ 2 = (9 / 25 : ℚ) * (m : ℚ) ^ 2 := by
      have : (n : ℚ) = 3 / 5 * (m : ℚ) := by linarith
      rw [this]; ring
    have hE_lo : 27 * (m : ℚ) ^ 2 ≤ 25 * (G.edgeFinset.card : ℚ) := by
      have hE_Q : 3 * (n : ℚ) ^ 2 ≤ (G.edgeFinset.card : ℚ) := by exact_mod_cast hE
      rw [hn_eq] at hE_Q
      linarith
    have hE_hi : 2 * (G.edgeFinset.card : ℚ) ≤ 3 * (m : ℚ) ^ 2 := by exact_mod_cast hE_upper
    have hprod : 0 ≤ (25 * (G.edgeFinset.card : ℚ) - 27 * (m : ℚ) ^ 2) *
        (3 * (m : ℚ) ^ 2 - 2 * (G.edgeFinset.card : ℚ)) := by
      have h1 : 0 ≤ 25 * (G.edgeFinset.card : ℚ) - 27 * (m : ℚ) ^ 2 := by linarith
      have h2 : 0 ≤ 3 * (m : ℚ) ^ 2 - 2 * (G.edgeFinset.card : ℚ) := by linarith
      exact mul_nonneg h1 h2
    have hm2_nonneg : 0 ≤ (m : ℚ) ^ 2 * (25 * (G.edgeFinset.card : ℚ) - 27 * (m : ℚ) ^ 2) := by
      have h1 : 0 ≤ 25 * (G.edgeFinset.card : ℚ) - 27 * (m : ℚ) ^ 2 := by linarith
      exact mul_nonneg (sq_nonneg _) h1
    have hid_Q : 2 * (G.edgeFinset.card : ℚ) * (3983 * (n : ℚ) ^ 2 / 4050 : ℚ) -
        ((2 / 3 : ℚ) * (G.edgeFinset.card : ℚ) ^ 2 +
          ((24 / 25 : ℚ) ^ 2 / 2) * (m : ℚ) ^ 2 * (3 * (m : ℚ) ^ 2 - (G.edgeFinset.card : ℚ)) -
          4 * (7 / 25 : ℚ) * (m : ℚ) ^ 2 * (G.edgeFinset.card : ℚ) +
          12 * (13 / 500 : ℚ) * (m : ℚ) ^ 4) =
        (1 / 75 : ℚ) * ((25 * (G.edgeFinset.card : ℚ) - 27 * (m : ℚ) ^ 2) *
          (3 * (m : ℚ) ^ 2 - 2 * (G.edgeFinset.card : ℚ))) +
        (128 / 5625 : ℚ) * ((m : ℚ) ^ 2 * (25 * (G.edgeFinset.card : ℚ) - 27 * (m : ℚ) ^ 2)) := by
      rw [hn_eq]; ring
    linarith
  linarith

theorem erdos23_of_3col_balanced_zero_imbalance {n m : ℕ} {V : Type} [Fintype V]
    (hcard : Fintype.card V = 5 * n) (G : SimpleGraph V) (hG : G.CliqueFree 3)
    (col : V → Fin 3) (hcol : ∀ x y, G.Adj x y → col x ≠ col y)
    (hsz : ∀ i : Fin 3, ((univ : Finset V).filter (fun v => col v = i)).card = m)
    (hbal : ∀ x : V,
      ((univ : Finset V).filter (fun y => col y = col x + 1 ∧ G.Adj x y)).card =
      ((univ : Finset V).filter (fun y => col y = col x + 2 ∧ G.Adj x y)).card) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ n ^ 2 := by
  by_cases hE : G.edgeFinset.card ≤ 3 * n ^ 2
  · obtain ⟨H, hle, hbip, h3⟩ := three_choice_bipartite_le G (cls col 0) (cls col 1) (cls col 2)
      (cls_disjoint col (fin3_distinct 0).1)
      (cls_disjoint col (fin3_distinct 0).2.1)
      (cls_disjoint col (fin3_distinct 0).2.2)
      (cls_union col 0) (cls_indep hcol 0) (cls_indep hcol 1) (cls_indep hcol 2)
    exact ⟨H, hle, hbip, by omega⟩
  · have hE_ge : 3 * n ^ 2 ≤ G.edgeFinset.card := le_of_not_ge hE
    obtain ⟨H, hle, hbip, hm⟩ := erdos23_of_3col_balanced_zero_imbalance_margin hcard G hG col hcol hsz hbal hE_ge
    exact ⟨H, hle, hbip, by omega⟩

/-! ## Section 5: Positive-imbalance certificates Cert1, Cert2, Cert3 -/

lemma three_class_dsym_sum_le {V : Type} [Fintype V] (G : SimpleGraph V) (hG : G.CliqueFree 3)
    (col : V → Fin 3) (hcol : ∀ x y, G.Adj x y → col x ≠ col y)
    {m : ℕ} (hm : 0 < m) (hsz : ∀ k : Fin 3, (cls col k).card = m)
    {K : ℚ} (hcut : ∀ i : Fin 3, ∀ w ∈ cls col i,
      K ≤ (nsVal G (cls col (i + 1)) (cls col (i + 2)) (cls col i) w : ℚ))
    (hE_pos : 0 < G.edgeFinset.card) (a : ℚ) :
    2 * (G.edgeFinset.card : ℚ) * K ≤
      (2 / 3 : ℚ) * (G.edgeFinset.card : ℚ) ^ 2 +
        (∑ i : Fin 3, ∑ p ∈ dirPair G col i,
          (((d1 G col p.1 : ℚ) + (d2 G col p.1 : ℚ)) * (2 * (d2 G col p.2 : ℚ) - (d1 G col p.2 : ℚ)) +
           ((d1 G col p.2 : ℚ) + (d2 G col p.2 : ℚ)) * (2 * (d1 G col p.1 : ℚ) - (d2 G col p.1 : ℚ)))) +
        (a ^ 2 / 2) * (m : ℚ) ^ 2 * (3 * (m : ℚ) ^ 2 - (G.edgeFinset.card : ℚ)) -
        4 * a * (m : ℚ) * ∑ x : V, (d1 G col x : ℚ) * (d2 G col x : ℚ) := by
  by_contra hlt
  push Not at hlt
  set E : ℚ := (G.edgeFinset.card : ℚ)
  set RHS : ℚ := (2 / 3 : ℚ) * E ^ 2 +
      (∑ i : Fin 3, ∑ p ∈ dirPair G col i,
        (((d1 G col p.1 : ℚ) + (d2 G col p.1 : ℚ)) * (2 * (d2 G col p.2 : ℚ) - (d1 G col p.2 : ℚ)) +
         ((d1 G col p.2 : ℚ) + (d2 G col p.2 : ℚ)) * (2 * (d1 G col p.1 : ℚ) - (d2 G col p.1 : ℚ)))) +
      (a ^ 2 / 2) * (m : ℚ) ^ 2 * (3 * (m : ℚ) ^ 2 - E) -
      4 * a * (m : ℚ) * ∑ x : V, (d1 G col x : ℚ) * (d2 G col x : ℚ)
  have hE_Q : 0 < E := Nat.cast_pos.2 hE_pos
  have hdelta_pos : 0 < (2 * E * K - RHS) / (4 * E) := by
    apply div_pos <;> linarith
  set K' : ℚ := K - (2 * E * K - RHS) / (4 * E)
  have hcut' : ∀ i : Fin 3, ∀ w ∈ cls col i,
      K' < (nsVal G (cls col (i + 1)) (cls col (i + 2)) (cls col i) w : ℚ) := by
    intro i w hw
    have hle := hcut i w hw
    dsimp only [K']
    linarith
  have hstrict := three_class_dsym_sum_bound G hG col hcol hm hsz hcut' hE_pos a
  have hE0 : E ≠ 0 := ne_of_gt hE_Q
  have heq : 2 * E * K' = (2 * E * K + RHS) / 2 := by
    dsimp only [K']
    field_simp [hE0]
    ring
  change 2 * E * K' < RHS at hstrict
  linarith

lemma edge_rewrite_pt_rat {m : ℚ} (hm0 : m ≠ 0) (l1 r1 l2 r2 : ℚ) :
    ((l1 + r1) * (2 * r2 - l2) + (l2 + r2) * (2 * l1 - r1)) -
      5 * (r1 * (l1 - r1) - l2 * (l2 - r2)) =
      m ^ 2 * (4 * (r1 / m) * (l2 / m) +
        10 * ((l2 / m) - (r1 / m)) * (((l1 - r1) / (2 * m)) - ((r2 - l2) / (2 * m))) +
        16 * ((l1 - r1) / (2 * m)) * ((r2 - l2) / (2 * m))) := by
  field_simp [hm0]
  ring

lemma dirPair_dsym_edge_rewrite {V : Type} [Fintype V] (G : SimpleGraph V) (col : V → Fin 3)
    {m : ℕ} (hm : 0 < m) :
    (∑ i : Fin 3, ∑ p ∈ dirPair G col i,
      (((d1 G col p.1 : ℚ) + (d2 G col p.1 : ℚ)) * (2 * (d2 G col p.2 : ℚ) - (d1 G col p.2 : ℚ)) +
       ((d1 G col p.2 : ℚ) + (d2 G col p.2 : ℚ)) * (2 * (d1 G col p.1 : ℚ) - (d2 G col p.1 : ℚ)))) =
    (m : ℚ) ^ 2 * ∑ i : Fin 3, ∑ p ∈ dirPair G col i,
      (4 * ((d2 G col p.1 : ℚ) / m) * ((d1 G col p.2 : ℚ) / m) +
       10 * (((d1 G col p.2 : ℚ) / m) - ((d2 G col p.1 : ℚ) / m)) *
         ((((d1 G col p.1 : ℚ) - (d2 G col p.1 : ℚ)) / (2 * m)) -
          (((d2 G col p.2 : ℚ) - (d1 G col p.2 : ℚ)) / (2 * m))) +
       16 * (((d1 G col p.1 : ℚ) - (d2 G col p.1 : ℚ)) / (2 * m)) *
         (((d2 G col p.2 : ℚ) - (d1 G col p.2 : ℚ)) / (2 * m))) := by
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have hcyc := cyclic_zero_sum_eq_zero G col
  rw [Finset.mul_sum]
  have hsub :
      (∑ i : Fin 3, ∑ p ∈ dirPair G col i,
        (((d1 G col p.1 : ℚ) + (d2 G col p.1 : ℚ)) * (2 * (d2 G col p.2 : ℚ) - (d1 G col p.2 : ℚ)) +
         ((d1 G col p.2 : ℚ) + (d2 G col p.2 : ℚ)) * (2 * (d1 G col p.1 : ℚ) - (d2 G col p.1 : ℚ)))) -
      5 * (∑ i : Fin 3, ∑ p ∈ dirPair G col i,
        ((d2 G col p.1 : ℚ) * ((d1 G col p.1 : ℚ) - (d2 G col p.1 : ℚ)) -
         (d1 G col p.2 : ℚ) * ((d1 G col p.2 : ℚ) - (d2 G col p.2 : ℚ)))) =
      ∑ i : Fin 3, (m : ℚ) ^ 2 * ∑ p ∈ dirPair G col i,
        (4 * ((d2 G col p.1 : ℚ) / m) * ((d1 G col p.2 : ℚ) / m) +
         10 * (((d1 G col p.2 : ℚ) / m) - ((d2 G col p.1 : ℚ) / m)) *
           ((((d1 G col p.1 : ℚ) - (d2 G col p.1 : ℚ)) / (2 * m)) -
            (((d2 G col p.2 : ℚ) - (d1 G col p.2 : ℚ)) / (2 * m))) +
         16 * (((d1 G col p.1 : ℚ) - (d2 G col p.1 : ℚ)) / (2 * m)) *
           (((d2 G col p.2 : ℚ) - (d1 G col p.2 : ℚ)) / (2 * m))) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    exact edge_rewrite_pt_rat hm0 _ _ _ _
  rw [hcyc, mul_zero, sub_zero] at hsub
  exact hsub

lemma vertex_quad_rewrite_rat {m : ℚ} (hm0 : m ≠ 0) (l r a b c μ : ℚ) :
    m ^ 3 * (4 * (a * ((l / m + r / m) / 2) ^ 2 + b * ((l / m + r / m) / 2) + c) +
      (4 * μ - 4 * a) * ((l / m - r / m) / 2) ^ 2) =
    4 * a * m * (l * r) + 2 * b * m ^ 2 * (l + r) + 4 * c * m ^ 3 + μ * m * (l - r) ^ 2 := by
  field_simp [hm0]
  ring

theorem erdos23_of_3col_balanced_pos_cert {n m : ℕ} {V : Type} [Fintype V]
    (hcard : Fintype.card V = 5 * n) (G : SimpleGraph V) (hG : G.CliqueFree 3)
    (col : V → Fin 3) (hcol : ∀ x y, G.Adj x y → col x ≠ col y)
    (hsz : ∀ i : Fin 3, (cls col i).card = m)
    (hE_pos : 0 < G.edgeFinset.card)
    (α β a b c μ : ℚ) (hα0 : 0 < α) (hα2 : α ≤ 2) (hβ8 : 8 ≤ β) (hrel : α * (β + 8) = 50)
    (hvert : ∀ l r : ℚ, 0 ≤ l → l ≤ 1 → 0 ≤ r → r ≤ 1 →
      let h := (l + r) / 2
      let d := (l - r) / 2
      l * H_rat α r + r * H_rat α l + 2 * β * h * d ^ 2 <
        4 * (a * h ^ 2 + b * h + c) + (4 * μ - 4 * a) * d ^ 2)
    (hcert :
      (2 / 3 : ℚ) * (G.edgeFinset.card : ℚ) ^ 2 +
        (a ^ 2 / 2) * (m : ℚ) ^ 2 * (3 * (m : ℚ) ^ 2 - (G.edgeFinset.card : ℚ)) +
        4 * b * (m : ℚ) ^ 2 * (G.edgeFinset.card : ℚ) +
        12 * c * (m : ℚ) ^ 4 +
        μ * (m : ℚ) * ∑ x : V, ((d1 G col x : ℚ) - (d2 G col x : ℚ)) ^ 2 ≤
        2 * (G.edgeFinset.card : ℚ) * ((n : ℚ) ^ 2 + 1)) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ n ^ 2 := by
  by_cases hn0 : n = 0
  · subst hn0
    have hV0 : Fintype.card V = 0 := by simpa using hcard
    have hE0 : G.edgeFinset = ∅ := by
      ext e; induction e using Sym2.ind with | _ u v =>
      exact False.elim (Fintype.card_eq_zero_iff.1 hV0 |>.false u)
    refine ⟨⊥, bot_le, ⟨Coloring.mk (fun _ => 0) (fun h => False.elim h)⟩, ?_⟩
    simp [hE0]
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  have hV_cls : Fintype.card V = 3 * m := card_V_eq_3m col hsz
  have hm_pos : 0 < m := by omega
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm_pos.ne'
  by_contra hnone
  push Not at hnone
  have hcut : ∀ i : Fin 3, ∀ w ∈ cls col i,
      ((n : ℚ) ^ 2 + 1) ≤ (nsVal G (cls col (i + 1)) (cls col (i + 2)) (cls col i) w : ℚ) := by
    intro i w _
    obtain ⟨H, hle, hbip, hns⟩ := ns_bipartite_le G hG (cls col (i + 1)) (cls col (i + 2)) (cls col i)
      (cls_disjoint col (fin3_distinct i).2.2)
      (cls_disjoint col (fin3_distinct i).1).symm
      (cls_disjoint col (fin3_distinct i).2.1).symm
      (by rw [← cls_union col i]; ext x; simp only [Finset.mem_union]; tauto)
      (cls_indep hcol (i + 1)) (cls_indep hcol (i + 2)) (cls_indep hcol i) w
    have hlt := hnone H hle hbip
    have hle_N : n ^ 2 + 1 ≤ nsVal G (cls col (i + 1)) (cls col (i + 2)) (cls col i) w := by omega
    exact_mod_cast hle_N
  have hdsym := three_class_dsym_sum_le G hG col hcol hm_pos hsz hcut hE_pos a
  have hedge_le : (∑ i : Fin 3, ∑ p ∈ dirPair G col i,
      (((d1 G col p.1 : ℚ) + (d2 G col p.1 : ℚ)) * (2 * (d2 G col p.2 : ℚ) - (d1 G col p.2 : ℚ)) +
       ((d1 G col p.2 : ℚ) + (d2 G col p.2 : ℚ)) * (2 * (d1 G col p.1 : ℚ) - (d2 G col p.1 : ℚ)))) ≤
      (m : ℚ) ^ 3 * ∑ x : V,
        let l := (d1 G col x : ℚ) / m
        let r := (d2 G col x : ℚ) / m
        let h := (l + r) / 2
        let px := (l - r) / 2
        (l * H_rat α r + r * H_rat α l + 2 * β * h * px ^ 2) := by
    rw [dirPair_dsym_edge_rewrite G col hm_pos, ← vertex_edge_H_sum G col hm_pos α β]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun p hp => ?_
    set u := (d2 G col p.1 : ℚ) / m
    set v := (d1 G col p.2 : ℚ) / m
    set px := ((d1 G col p.1 : ℚ) - (d2 G col p.1 : ℚ)) / (2 * m)
    set qf := ((d2 G col p.2 : ℚ) - (d1 G col p.2 : ℚ)) / (2 * m)
    have hq_eq : (((d2 G col p.2 : ℚ) - (d1 G col p.2 : ℚ)) / (2 * m)) ^ 2 = qf ^ 2 := rfl
    have huv : u + v ≤ 1 := by
      have hdeg := dirPair_deg_sum_le G hG col hsz hp
      have hmpos : (0 : ℚ) < m := Nat.cast_pos.2 hm_pos
      have h1 : (d2 G col p.1 : ℚ) + (d1 G col p.2 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hdeg
      dsimp only [u, v]
      rw [← add_div, div_le_one hmpos]
      exact h1
    have hq1 := edge_quad_bound hα0 hβ8 hrel u v px qf
    have hq2 := edge_H_alpha_bound hα2 huv
    linarith
  have hV_nonempty : (univ : Finset V).Nonempty := by
    rw [← Finset.card_pos, Finset.card_univ, hV_cls]
    omega
  have hvert_sum : (m : ℚ) ^ 3 * ∑ x : V,
        (let l := (d1 G col x : ℚ) / m
         let r := (d2 G col x : ℚ) / m
         let h := (l + r) / 2
         let px := (l - r) / 2
         l * H_rat α r + r * H_rat α l + 2 * β * h * px ^ 2) <
      (m : ℚ) ^ 3 * ∑ x : V,
        (let l := (d1 G col x : ℚ) / m
         let r := (d2 G col x : ℚ) / m
         let h := (l + r) / 2
         let px := (l - r) / 2
         4 * (a * h ^ 2 + b * h + c) + (4 * μ - 4 * a) * px ^ 2) := by
    refine mul_lt_mul_of_pos_left ?_ (pow_pos (Nat.cast_pos.2 hm_pos) 3)
    refine Finset.sum_lt_sum_of_nonempty hV_nonempty fun x _ => ?_
    have hmpos : (0 : ℚ) < m := Nat.cast_pos.2 hm_pos
    have hd1_le : d1 G col x ≤ m := by
      calc d1 G col x = ((cls col (col x + 1)).filter (G.Adj x)).card := rfl
        _ ≤ (cls col (col x + 1)).card := Finset.card_filter_le _ _
        _ = m := hsz _
    have hd2_le : d2 G col x ≤ m := by
      calc d2 G col x = ((cls col (col x + 2)).filter (G.Adj x)).card := rfl
        _ ≤ (cls col (col x + 2)).card := Finset.card_filter_le _ _
        _ = m := hsz _
    have hl0 : 0 ≤ (d1 G col x : ℚ) / m := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hr0 : 0 ≤ (d2 G col x : ℚ) / m := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hl1 : (d1 G col x : ℚ) / m ≤ 1 := by
      rw [div_le_one hmpos]; exact_mod_cast hd1_le
    have hr1 : (d2 G col x : ℚ) / m ≤ 1 := by
      rw [div_le_one hmpos]; exact_mod_cast hd2_le
    exact hvert _ _ hl0 hl1 hr0 hr1
  have hrhs_eval : (m : ℚ) ^ 3 * ∑ x : V,
        (let l := (d1 G col x : ℚ) / m
         let r := (d2 G col x : ℚ) / m
         let h := (l + r) / 2
         let px := (l - r) / 2
         4 * (a * h ^ 2 + b * h + c) + (4 * μ - 4 * a) * px ^ 2) =
      4 * a * (m : ℚ) * ∑ x : V, (d1 G col x : ℚ) * (d2 G col x : ℚ) +
      4 * b * (m : ℚ) ^ 2 * (G.edgeFinset.card : ℚ) +
      12 * c * (m : ℚ) ^ 4 +
      μ * (m : ℚ) * ∑ x : V, ((d1 G col x : ℚ) - (d2 G col x : ℚ)) ^ 2 := by
    rw [Finset.mul_sum]
    have hpt : ∀ x : V,
        (m : ℚ) ^ 3 * (4 * (a * (((d1 G col x : ℚ) / m + (d2 G col x : ℚ) / m) / 2) ^ 2 +
            b * (((d1 G col x : ℚ) / m + (d2 G col x : ℚ) / m) / 2) + c) +
          (4 * μ - 4 * a) * (((d1 G col x : ℚ) / m - (d2 G col x : ℚ) / m) / 2) ^ 2) =
        4 * a * (m : ℚ) * ((d1 G col x : ℚ) * (d2 G col x : ℚ)) +
        2 * b * (m : ℚ) ^ 2 * ((d1 G col x : ℚ) + (d2 G col x : ℚ)) +
        4 * c * (m : ℚ) ^ 3 +
        μ * (m : ℚ) * ((d1 G col x : ℚ) - (d2 G col x : ℚ)) ^ 2 :=
      fun x => vertex_quad_rewrite_rat hm0 _ _ a b c μ
    rw [Finset.sum_congr rfl fun x _ => hpt x]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      hV_cls, nsmul_eq_mul, sum_d1_eq_E G col hcol, sum_d2_eq_E G col hcol]
    push_cast
    ring
  linarith

lemma vertex_gap_symm {α β a b c μ l r : ℚ} :
    (4 * (a * ((r + l) / 2) ^ 2 + b * ((r + l) / 2) + c) +
      (4 * μ - 4 * a) * ((r - l) / 2) ^ 2 -
      (r * H_rat α l + l * H_rat α r + 2 * β * ((r + l) / 2) * ((r - l) / 2) ^ 2)) =
    (4 * (a * ((l + r) / 2) ^ 2 + b * ((l + r) / 2) + c) +
      (4 * μ - 4 * a) * ((l - r) / 2) ^ 2 -
      (l * H_rat α r + r * H_rat α l + 2 * β * ((l + r) / 2) * ((l - r) / 2) ^ 2)) := by
  ring

lemma cert_r1_poly_eq (α β a b c μ h d : ℚ)
    (hl : h + d ≤ 1 / 2) (hr : h - d ≤ 1 / 2) :
    4 * (a * h ^ 2 + b * h + c) + (4 * μ - 4 * a) * d ^ 2 -
      ((h + d) * H_rat α (h - d) + (h - d) * H_rat α (h + d) + 2 * β * h * d ^ 2) =
    4 * (a * h ^ 2 + b * h + c - h ^ 3) + ((4 * μ - 4 * a) - (2 * β - 4) * h) * d ^ 2 := by
  simp only [H_rat, hl, hr, ↓reduceIte]
  ring

lemma cert_r2_poly_eq (α β a b c μ h d : ℚ)
    (hl : ¬ (h + d ≤ 1 / 2)) (hr : ¬ (h - d ≤ 1 / 2)) :
    4 * (a * h ^ 2 + b * h + c) + (4 * μ - 4 * a) * d ^ 2 -
      ((h + d) * H_rat α (h - d) + (h - d) * H_rat α (h + d) + 2 * β * h * d ^ 2) =
    (4 * (a * h ^ 2 + b * h + c - h * (1 - h) * (3 * h - 1)) - 2 * α * h * (2 * h - 1) ^ 2) +
      ((4 * μ - 4 * a + 16 - 8 * α) - (2 * β + 12 - 8 * α) * h) * d ^ 2 := by
  simp only [H_rat, hl, hr, ↓reduceIte]
  ring

lemma bernstein_t_sum (t : ℚ) :
    (1 - t) ^ 3 + 3 * t * (1 - t) ^ 2 + 3 * t ^ 2 * (1 - t) + t ^ 3 = 1 := by
  ring

lemma bernstein_cubic_pos (c0 c1 c2 c3 s : ℚ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (h0 : 0 < c0) (h1 : 0 < c1) (h2 : 0 < c2) (h3 : 0 < c3) :
    0 < c0 * (1 - s) ^ 3 + 3 * c1 * s * (1 - s) ^ 2 + 3 * c2 * s ^ 2 * (1 - s) + c3 * s ^ 3 := by
  have hs' : 0 ≤ 1 - s := by linarith
  have hsum : (1 - s) ^ 3 + 3 * s * (1 - s) ^ 2 + 3 * s ^ 2 * (1 - s) + s ^ 3 = 1 :=
    bernstein_t_sum s
  have hw0 : 0 ≤ (1 - s) ^ 3 := by positivity
  have hw1 : 0 ≤ 3 * s * (1 - s) ^ 2 := by positivity
  have hw2 : 0 ≤ 3 * s ^ 2 * (1 - s) := by positivity
  have hw3 : 0 ≤ s ^ 3 := by positivity
  by_contra hle
  push Not at hle
  have ht0 : 0 ≤ c0 * (1 - s) ^ 3 := by positivity
  have ht1 : 0 ≤ 3 * c1 * s * (1 - s) ^ 2 := by positivity
  have ht2 : 0 ≤ 3 * c2 * s ^ 2 * (1 - s) := by positivity
  have ht3 : 0 ≤ c3 * s ^ 3 := by positivity
  have hz0 : c0 * (1 - s) ^ 3 = 0 := by linarith
  have hz1 : 3 * c1 * s * (1 - s) ^ 2 = 0 := by linarith
  have hz2 : 3 * c2 * s ^ 2 * (1 - s) = 0 := by linarith
  have hz3 : c3 * s ^ 3 = 0 := by linarith
  have hw0z : (1 - s) ^ 3 = 0 := by nlinarith
  have hw1z : 3 * s * (1 - s) ^ 2 = 0 := by nlinarith
  have hw2z : 3 * s ^ 2 * (1 - s) = 0 := by nlinarith
  have hw3z : s ^ 3 = 0 := by nlinarith
  linarith

lemma cert1_r3_poly_eq (s t : ℚ) :
    let l := (1 + s) / 2
    let r := (1 - t) / 2
    let h := (l + r) / 2
    let d := (l - r) / 2
    4 * ((49 / 50 : ℚ) * h ^ 2 - (59 / 200) * h + 29 / 1000) +
        (4 * 25 - 4 * (49 / 50)) * d ^ 2 -
      (l * (2 * r ^ 2) + r * (2 * (1 - l) * (3 * l - 1) + (2 / 3) * (2 * l - 1) ^ 2) +
        2 * 67 * h * d ^ 2) =
    ((3 / 500 : ℚ) * (1 - s) ^ 3 + 3 * (-47 / 3000) * s * (1 - s) ^ 2 +
        3 * (14203 / 18000) * s ^ 2 * (1 - s) + (3917 / 12000) * s ^ 3) * (1 - t) ^ 3 +
    3 * ((83 / 3000 : ℚ) * (1 - s) ^ 3 + 3 * (4199 / 9000) * s * (1 - s) ^ 2 +
        3 * (156913 / 108000) * s ^ 2 * (1 - s) + (16073 / 18000) * s ^ 3) *
      t * (1 - t) ^ 2 +
    3 * ((1307 / 2000 : ℚ) * (1 - s) ^ 3 + 3 * (63281 / 36000) * s * (1 - s) ^ 2 +
        3 * (84527 / 27000) * s ^ 2 * (1 - s) + (3013 / 1125) * s ^ 3) *
      t ^ 2 * (1 - t) +
    ((15909 / 4000 : ℚ) * (1 - s) ^ 3 + 3 * (35711 / 6000) * s * (1 - s) ^ 2 +
        3 * (1979 / 250) * s ^ 2 * (1 - s) + (972 / 125) * s ^ 3) * t ^ 3 := by
  ring

lemma cert1_col0_pos (s : ℚ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 < (3 / 500 : ℚ) * (1 - s) ^ 3 + 3 * (-47 / 3000) * s * (1 - s) ^ 2 +
      3 * (14203 / 18000) * s ^ 2 * (1 - s) + (3917 / 12000) * s ^ 3 := by
  have hs' : 0 ≤ 1 - s := by linarith
  have hid : (3 / 500 : ℚ) * (1 - s) ^ 3 + 3 * (-47 / 3000) * s * (1 - s) ^ 2 +
      3 * (14203 / 18000) * s ^ 2 * (1 - s) + (3917 / 12000) * s ^ 3 =
      (1 - s) * ((500 / 3 : ℚ) * ((3 / 500 : ℚ) * (1 - s) - (47 / 2000 : ℚ) * s) ^ 2 +
        (18201 / 8000 : ℚ) * s ^ 2) + (3917 / 12000 : ℚ) * s ^ 3 := by
    ring
  rw [hid]
  by_cases hs_zero : s = 0
  · subst hs_zero; norm_num
  · have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs_zero)
    have hfirst : 0 ≤ (1 - s) * ((500 / 3 : ℚ) * ((3 / 500 : ℚ) * (1 - s) - (47 / 2000 : ℚ) * s) ^ 2 +
        (18201 / 8000 : ℚ) * s ^ 2) := by positivity
    have hlast : 0 < (3917 / 12000 : ℚ) * s ^ 3 := by positivity
    linarith

lemma neg_mul_sq_le_of_sq_le {c d e : ℚ} (hc : c ≤ 0) (hd : d ^ 2 ≤ e ^ 2) :
    c * e ^ 2 ≤ c * d ^ 2 := by
  nlinarith

lemma sq_le_of_neg_le_le {d e : ℚ} (h1 : -e ≤ d) (h2 : d ≤ e) : d ^ 2 ≤ e ^ 2 := by
  nlinarith

lemma cert1_vertex_strict (l r : ℚ) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    let h := (l + r) / 2
    let d := (l - r) / 2
    l * H_rat (2 / 3) r + r * H_rat (2 / 3) l + 2 * 67 * h * d ^ 2 <
      4 * ((49 / 50 : ℚ) * h ^ 2 - (59 / 200) * h + 29 / 1000) +
        (4 * 25 - 4 * (49 / 50)) * d ^ 2 := by
  suffices hmain : ∀ u v : ℚ, 0 ≤ v → v ≤ u → u ≤ 1 →
      let h := (u + v) / 2
      let d := (u - v) / 2
      0 < 4 * ((49 / 50 : ℚ) * h ^ 2 - (59 / 200) * h + 29 / 1000) +
          (4 * 25 - 4 * (49 / 50)) * d ^ 2 -
        (u * H_rat (2 / 3) v + v * H_rat (2 / 3) u + 2 * 67 * h * d ^ 2) by
    rcases le_total r l with hrl | hlr
    · have := hmain l r hr0 hrl hl1
      linarith
    · have := hmain r l hl0 hlr hr1
      have hsym := vertex_gap_symm (α := 2 / 3) (β := 67) (a := 49 / 50) (b := -59 / 200)
        (c := 29 / 1000) (μ := 25) (l := l) (r := r)
      dsimp only at this hsym
      linarith [hsym]
  intro u v hv0 hvu hu1
  set h := (u + v) / 2
  set d := (u - v) / 2
  have hu_eq : h + d = u := by dsimp [h, d]; ring
  have hv_eq : h - d = v := by dsimp [h, d]; ring
  have hd0 : 0 ≤ d := by dsimp [d]; linarith
  have hh0 : 0 ≤ h := by dsimp [h]; linarith
  have hh1 : h ≤ 1 := by dsimp [h]; linarith
  by_cases hu_half : u ≤ 1 / 2
  · have hv_half : v ≤ 1 / 2 := le_trans hvu hu_half
    have hl' : h + d ≤ 1 / 2 := by rw [hu_eq]; exact hu_half
    have hr' : h - d ≤ 1 / 2 := by rw [hv_eq]; exact hv_half
    have hpoly := cert_r1_poly_eq (2 / 3) 67 (49 / 50) (-59 / 200) (29 / 1000) 25 h d hl' hr'
    rw [hu_eq, hv_eq] at hpoly
    have hpoly' : 4 * ((49 / 50 : ℚ) * h ^ 2 - (59 / 200) * h + 29 / 1000) +
          (4 * 25 - 4 * (49 / 50)) * d ^ 2 -
          (u * H_rat (2 / 3) v + v * H_rat (2 / 3) u + 2 * 67 * h * d ^ 2) =
        4 * ((49 / 50 : ℚ) * h ^ 2 + (-59 / 200) * h + 29 / 1000 - h ^ 3) +
          (4 * 25 - 4 * (49 / 50) - (2 * 67 - 4) * h) * d ^ 2 := by linarith [hpoly]
    dsimp only
    rw [hpoly']
    have hh_half : h ≤ 1 / 2 := by dsimp [h]; linarith
    have hg1 : 0 ≤ (4 * 25 - 4 * (49 / 50 : ℚ) - (2 * 67 - 4) * h) * d ^ 2 := by
      have hg : 0 ≤ 4 * 25 - 4 * (49 / 50 : ℚ) - (2 * 67 - 4) * h := by linarith
      positivity
    have hf1 : 4 * ((49 / 50 : ℚ) * h ^ 2 + (-59 / 200) * h + 29 / 1000 - h ^ 3) =
        (2 - 4 * h) * (h - 6 / 25) ^ 2 + (13 / 1250 : ℚ) * h + 1 / 1250 := by ring
    have hf1_pos : 0 < (2 - 4 * h) * (h - 6 / 25) ^ 2 + (13 / 1250 : ℚ) * h + 1 / 1250 := by
      have h24 : 0 ≤ 2 - 4 * h := by linarith
      have hsq : 0 ≤ (2 - 4 * h) * (h - 6 / 25) ^ 2 := by positivity
      linarith
    linarith
  · have hu_gt : 1 / 2 < u := lt_of_not_ge hu_half
    by_cases hv_half : v ≤ 1 / 2
    · set s : ℚ := 2 * u - 1
      set t : ℚ := 1 - 2 * v
      have hs0 : 0 ≤ s := by dsimp [s]; linarith
      have hs1 : s ≤ 1 := by dsimp [s]; linarith
      have ht0 : 0 ≤ t := by dsimp [t]; linarith
      have ht1 : t ≤ 1 := by dsimp [t]; linarith
      have hu_s : u = (1 + s) / 2 := by dsimp [s]; ring
      have hv_t : v = (1 - t) / 2 := by dsimp [t]; ring
      have hHu : H_rat (2 / 3) u = 2 * (1 - u) * (3 * u - 1) + (2 / 3) * (2 * u - 1) ^ 2 := by
        simp only [H_rat, hu_half, ↓reduceIte]
      have hHv : H_rat (2 / 3) v = 2 * v ^ 2 := by
        simp only [H_rat, hv_half, ↓reduceIte]
      rw [hHu, hHv]
      dsimp only [h, d]
      rw [hu_s, hv_t, cert1_r3_poly_eq s t]
      have hc0 := cert1_col0_pos s hs0 hs1
      have hc1 := bernstein_cubic_pos (83 / 3000) (4199 / 9000) (156913 / 108000) (16073 / 18000)
        s hs0 hs1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hc2 := bernstein_cubic_pos (1307 / 2000) (63281 / 36000) (84527 / 27000) (3013 / 1125)
        s hs0 hs1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hc3 := bernstein_cubic_pos (15909 / 4000) (35711 / 6000) (1979 / 250) (972 / 125)
        s hs0 hs1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      exact bernstein_cubic_pos _ _ _ _ t ht0 ht1 hc0 hc1 hc2 hc3
    · have hv_gt : 1 / 2 < v := lt_of_not_ge hv_half
      have hl' : ¬ (h + d ≤ 1 / 2) := by rw [hu_eq]; exact hu_half
      have hr' : ¬ (h - d ≤ 1 / 2) := by rw [hv_eq]; exact hv_half
      have hpoly := cert_r2_poly_eq (2 / 3) 67 (49 / 50) (-59 / 200) (29 / 1000) 25 h d hl' hr'
      rw [hu_eq, hv_eq] at hpoly
      have hpoly' : 4 * ((49 / 50 : ℚ) * h ^ 2 - (59 / 200) * h + 29 / 1000) +
            (4 * 25 - 4 * (49 / 50)) * d ^ 2 -
            (u * H_rat (2 / 3) v + v * H_rat (2 / 3) u + 2 * 67 * h * d ^ 2) =
          (4 * ((49 / 50 : ℚ) * h ^ 2 + (-59 / 200) * h + 29 / 1000 - h * (1 - h) * (3 * h - 1)) -
            2 * (2 / 3) * h * (2 * h - 1) ^ 2) +
            ((4 * 25 - 4 * (49 / 50) + 16 - 8 * (2 / 3)) - (2 * 67 + 12 - 8 * (2 / 3)) * h) * d ^ 2 := by
        linarith [hpoly]
      dsimp only
      rw [hpoly']
      have hh_gt : 1 / 2 < h := by dsimp [h]; linarith
      have hd_le_1h : d ≤ 1 - h := by dsimp [h, d]; linarith
      by_cases hh_cut : h ≤ 4003 / 5275
      · have hg2 : 0 ≤ ((4 * 25 - 4 * (49 / 50 : ℚ) + 16 - 8 * (2 / 3)) -
            (2 * 67 + 12 - 8 * (2 / 3)) * h) * d ^ 2 := by
          have hg : 0 ≤ (4 * 25 - 4 * (49 / 50 : ℚ) + 16 - 8 * (2 / 3)) -
              (2 * 67 + 12 - 8 * (2 / 3)) * h := by linarith
          positivity
        have hf2 : 4 * ((49 / 50 : ℚ) * h ^ 2 + (-59 / 200) * h + 29 / 1000 - h * (1 - h) * (3 * h - 1)) -
              2 * (2 / 3) * h * (2 * h - 1) ^ 2 =
            ((20 / 3 : ℚ) * h + 21 / 50) * (h - 43 / 80) ^ 2 + (97 / 8000 : ℚ) * h - 1709 / 320000 := by
          ring
        have hf2_pos : 0 < ((20 / 3 : ℚ) * h + 21 / 50) * (h - 43 / 80) ^ 2 +
            (97 / 8000 : ℚ) * h - 1709 / 320000 := by
          have h1 : 0 ≤ (20 / 3 : ℚ) * h + 21 / 50 := by linarith
          have h2 : 0 ≤ ((20 / 3 : ℚ) * h + 21 / 50) * (h - 43 / 80) ^ 2 := by positivity
          linarith
        linarith
      · have hg_neg : (4 * 25 - 4 * (49 / 50 : ℚ) + 16 - 8 * (2 / 3)) -
            (2 * 67 + 12 - 8 * (2 / 3)) * h ≤ 0 := by linarith
        have hd2_le : d ^ 2 ≤ (1 - h) ^ 2 := sq_le_of_neg_le_le (by linarith) hd_le_1h
        have hdrop := neg_mul_sq_le_of_sq_le hg_neg hd2_le
        have hcomb : (4 * ((49 / 50 : ℚ) * h ^ 2 + (-59 / 200) * h + 29 / 1000 - h * (1 - h) * (3 * h - 1)) -
              2 * (2 / 3) * h * (2 * h - 1) ^ 2) +
            ((4 * 25 - 4 * (49 / 50) + 16 - 8 * (2 / 3)) - (2 * 67 + 12 - 8 * (2 / 3)) * h) * (1 - h) ^ 2 =
            ((2504 / 15 : ℚ) - 134 * h) * (h - 4 / 5) ^ 2 + (9 / 50 : ℚ) * h + 19 / 750 := by
          ring
        have hcomb_pos : 0 < ((2504 / 15 : ℚ) - 134 * h) * (h - 4 / 5) ^ 2 +
            (9 / 50 : ℚ) * h + 19 / 750 := by
          have h1 : 0 ≤ (2504 / 15 : ℚ) - 134 * h := by linarith
          have h2 : 0 ≤ ((2504 / 15 : ℚ) - 134 * h) * (h - 4 / 5) ^ 2 := by positivity
          linarith
        linarith

lemma cert2_r3_poly_eq (s t : ℚ) :
    let l := (1 + s) / 2
    let r := (1 - t) / 2
    let h := (l + r) / 2
    let d := (l - r) / 2
    4 * ((29 / 25 : ℚ) * h ^ 2 - (43 / 100) * h + 27 / 500) +
        (4 * (23 / 2) - 4 * (29 / 25)) * d ^ 2 -
      (l * (2 * r ^ 2) + r * (2 * (1 - l) * (3 * l - 1) + (4 / 3) * (2 * l - 1) ^ 2) +
        2 * (59 / 2) * h * d ^ 2) =
    ((2 / 125 : ℚ) * (1 - s) ^ 3 + 3 * (7 / 750) * s * (1 - s) ^ 2 +
        3 * (13471 / 36000) * s ^ 2 * (1 - s) + (4529 / 24000) * s ^ 3) * (1 - t) ^ 3 +
    3 * ((17 / 750 : ℚ) * (1 - s) ^ 3 + 3 * (4093 / 18000) * s * (1 - s) ^ 2 +
        3 * (149461 / 216000) * s ^ 2 * (1 - s) + (17801 / 36000) * s ^ 3) *
      t * (1 - t) ^ 2 +
    3 * ((1159 / 4000 : ℚ) * (1 - s) ^ 3 + 3 * (56197 / 72000) * s * (1 - s) ^ 2 +
        3 * (76649 / 54000) * s ^ 2 * (1 - s) + (23123 / 18000) * s ^ 3) *
      t ^ 2 * (1 - t) +
    ((13913 / 8000 : ℚ) * (1 - s) ^ 3 + 3 * (31087 / 12000) * s * (1 - s) ^ 2 +
        3 * (6957 / 2000) * s ^ 2 * (1 - s) + (3481 / 1000) * s ^ 3) * t ^ 3 := by
  ring

lemma cert2_vertex_strict (l r : ℚ) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    let h := (l + r) / 2
    let d := (l - r) / 2
    l * H_rat (4 / 3) r + r * H_rat (4 / 3) l + 2 * (59 / 2) * h * d ^ 2 <
      4 * ((29 / 25 : ℚ) * h ^ 2 - (43 / 100) * h + 27 / 500) +
        (4 * (23 / 2) - 4 * (29 / 25)) * d ^ 2 := by
  suffices hmain : ∀ u v : ℚ, 0 ≤ v → v ≤ u → u ≤ 1 →
      let h := (u + v) / 2
      let d := (u - v) / 2
      0 < 4 * ((29 / 25 : ℚ) * h ^ 2 - (43 / 100) * h + 27 / 500) +
          (4 * (23 / 2) - 4 * (29 / 25)) * d ^ 2 -
        (u * H_rat (4 / 3) v + v * H_rat (4 / 3) u + 2 * (59 / 2) * h * d ^ 2) by
    rcases le_total r l with hrl | hlr
    · have := hmain l r hr0 hrl hl1
      linarith
    · have := hmain r l hl0 hlr hr1
      have hsym := vertex_gap_symm (α := 4 / 3) (β := 59 / 2) (a := 29 / 25) (b := -43 / 100)
        (c := 27 / 500) (μ := 23 / 2) (l := l) (r := r)
      dsimp only at this hsym
      linarith [hsym]
  intro u v hv0 hvu hu1
  set h := (u + v) / 2
  set d := (u - v) / 2
  have hu_eq : h + d = u := by dsimp [h, d]; ring
  have hv_eq : h - d = v := by dsimp [h, d]; ring
  have hd0 : 0 ≤ d := by dsimp [d]; linarith
  have hh0 : 0 ≤ h := by dsimp [h]; linarith
  have hh1 : h ≤ 1 := by dsimp [h]; linarith
  by_cases hu_half : u ≤ 1 / 2
  · have hv_half : v ≤ 1 / 2 := le_trans hvu hu_half
    have hl' : h + d ≤ 1 / 2 := by rw [hu_eq]; exact hu_half
    have hr' : h - d ≤ 1 / 2 := by rw [hv_eq]; exact hv_half
    have hpoly := cert_r1_poly_eq (4 / 3) (59 / 2) (29 / 25) (-43 / 100) (27 / 500) (23 / 2) h d hl' hr'
    rw [hu_eq, hv_eq] at hpoly
    have hpoly' : 4 * ((29 / 25 : ℚ) * h ^ 2 - (43 / 100) * h + 27 / 500) +
          (4 * (23 / 2) - 4 * (29 / 25)) * d ^ 2 -
          (u * H_rat (4 / 3) v + v * H_rat (4 / 3) u + 2 * (59 / 2) * h * d ^ 2) =
        4 * ((29 / 25 : ℚ) * h ^ 2 + (-43 / 100) * h + 27 / 500 - h ^ 3) +
          (4 * (23 / 2) - 4 * (29 / 25) - (2 * (59 / 2) - 4) * h) * d ^ 2 := by linarith [hpoly]
    dsimp only
    rw [hpoly']
    have hh_half : h ≤ 1 / 2 := by dsimp [h]; linarith
    have hg1 : 0 ≤ (4 * (23 / 2 : ℚ) - 4 * (29 / 25) - (2 * (59 / 2) - 4) * h) * d ^ 2 := by
      have hg : 0 ≤ 4 * (23 / 2 : ℚ) - 4 * (29 / 25) - (2 * (59 / 2) - 4) * h := by linarith
      positivity
    have hf1 : 4 * ((29 / 25 : ℚ) * h ^ 2 + (-43 / 100) * h + 27 / 500 - h ^ 3) =
        ((56 / 25 : ℚ) - 4 * h) * (h - 3 / 10) ^ 2 - (2 / 125 : ℚ) * h + 9 / 625 := by ring
    have hf1_pos : 0 < ((56 / 25 : ℚ) - 4 * h) * (h - 3 / 10) ^ 2 - (2 / 125 : ℚ) * h + 9 / 625 := by
      have h24 : 0 ≤ (56 / 25 : ℚ) - 4 * h := by linarith
      have hsq : 0 ≤ ((56 / 25 : ℚ) - 4 * h) * (h - 3 / 10) ^ 2 := by positivity
      linarith
    linarith
  · have hu_gt : 1 / 2 < u := lt_of_not_ge hu_half
    by_cases hv_half : v ≤ 1 / 2
    · set s : ℚ := 2 * u - 1
      set t : ℚ := 1 - 2 * v
      have hs0 : 0 ≤ s := by dsimp [s]; linarith
      have hs1 : s ≤ 1 := by dsimp [s]; linarith
      have ht0 : 0 ≤ t := by dsimp [t]; linarith
      have ht1 : t ≤ 1 := by dsimp [t]; linarith
      have hu_s : u = (1 + s) / 2 := by dsimp [s]; ring
      have hv_t : v = (1 - t) / 2 := by dsimp [t]; ring
      have hHu : H_rat (4 / 3) u = 2 * (1 - u) * (3 * u - 1) + (4 / 3) * (2 * u - 1) ^ 2 := by
        simp only [H_rat, hu_half, ↓reduceIte]
      have hHv : H_rat (4 / 3) v = 2 * v ^ 2 := by
        simp only [H_rat, hv_half, ↓reduceIte]
      rw [hHu, hHv]
      dsimp only [h, d]
      rw [hu_s, hv_t, cert2_r3_poly_eq s t]
      have hc0 := bernstein_cubic_pos (2 / 125) (7 / 750) (13471 / 36000) (4529 / 24000)
        s hs0 hs1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hc1 := bernstein_cubic_pos (17 / 750) (4093 / 18000) (149461 / 216000) (17801 / 36000)
        s hs0 hs1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hc2 := bernstein_cubic_pos (1159 / 4000) (56197 / 72000) (76649 / 54000) (23123 / 18000)
        s hs0 hs1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hc3 := bernstein_cubic_pos (13913 / 8000) (31087 / 12000) (6957 / 2000) (3481 / 1000)
        s hs0 hs1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      exact bernstein_cubic_pos _ _ _ _ t ht0 ht1 hc0 hc1 hc2 hc3
    · have hv_gt : 1 / 2 < v := lt_of_not_ge hv_half
      have hl' : ¬ (h + d ≤ 1 / 2) := by rw [hu_eq]; exact hu_half
      have hr' : ¬ (h - d ≤ 1 / 2) := by rw [hv_eq]; exact hv_half
      have hpoly := cert_r2_poly_eq (4 / 3) (59 / 2) (29 / 25) (-43 / 100) (27 / 500) (23 / 2) h d hl' hr'
      rw [hu_eq, hv_eq] at hpoly
      have hpoly' : 4 * ((29 / 25 : ℚ) * h ^ 2 - (43 / 100) * h + 27 / 500) +
            (4 * (23 / 2) - 4 * (29 / 25)) * d ^ 2 -
            (u * H_rat (4 / 3) v + v * H_rat (4 / 3) u + 2 * (59 / 2) * h * d ^ 2) =
          (4 * ((29 / 25 : ℚ) * h ^ 2 + (-43 / 100) * h + 27 / 500 - h * (1 - h) * (3 * h - 1)) -
            2 * (4 / 3) * h * (2 * h - 1) ^ 2) +
            ((4 * (23 / 2) - 4 * (29 / 25) + 16 - 8 * (4 / 3)) -
              (2 * (59 / 2) + 12 - 8 * (4 / 3)) * h) * d ^ 2 := by
        linarith [hpoly]
      dsimp only
      rw [hpoly']
      have hh_gt : 1 / 2 < h := by dsimp [h]; linarith
      have hd_le_1h : d ≤ 1 - h := by dsimp [h, d]; linarith
      by_cases hh_cut : h ≤ 3502 / 4525
      · have hg2 : 0 ≤ ((4 * (23 / 2 : ℚ) - 4 * (29 / 25) + 16 - 8 * (4 / 3)) -
            (2 * (59 / 2) + 12 - 8 * (4 / 3)) * h) * d ^ 2 := by
          have hg : 0 ≤ (4 * (23 / 2 : ℚ) - 4 * (29 / 25) + 16 - 8 * (4 / 3)) -
              (2 * (59 / 2) + 12 - 8 * (4 / 3)) * h := by linarith
          positivity
        have hf2 : 4 * ((29 / 25 : ℚ) * h ^ 2 + (-43 / 100) * h + 27 / 500 - h * (1 - h) * (3 * h - 1)) -
              2 * (4 / 3) * h * (2 * h - 1) ^ 2 =
            ((4 / 3 : ℚ) * h + 68 / 75) * (h - 3 / 5) ^ 2 + (83 / 375 : ℚ) * h - 69 / 625 := by
          ring
        have hf2_pos : 0 < ((4 / 3 : ℚ) * h + 68 / 75) * (h - 3 / 5) ^ 2 +
            (83 / 375 : ℚ) * h - 69 / 625 := by
          have h1 : 0 ≤ (4 / 3 : ℚ) * h + 68 / 75 := by linarith
          have h2 : 0 ≤ ((4 / 3 : ℚ) * h + 68 / 75) * (h - 3 / 5) ^ 2 := by positivity
          linarith
        linarith
      · have hg_neg : (4 * (23 / 2 : ℚ) - 4 * (29 / 25) + 16 - 8 * (4 / 3)) -
            (2 * (59 / 2) + 12 - 8 * (4 / 3)) * h ≤ 0 := by linarith
        have hd2_le : d ^ 2 ≤ (1 - h) ^ 2 := sq_le_of_neg_le_le (by linarith) hd_le_1h
        have hdrop := neg_mul_sq_le_of_sq_le hg_neg hd2_le
        have hcomb : (4 * ((29 / 25 : ℚ) * h ^ 2 + (-43 / 100) * h + 27 / 500 - h * (1 - h) * (3 * h - 1)) -
              2 * (4 / 3) * h * (2 * h - 1) ^ 2) +
            ((4 * (23 / 2) - 4 * (29 / 25) + 16 - 8 * (4 / 3)) -
              (2 * (59 / 2) + 12 - 8 * (4 / 3)) * h) * (1 - h) ^ 2 =
            ((5243 / 75 : ℚ) - 59 * h) * (h - 41 / 50) ^ 2 + (1589 / 7500 : ℚ) * h - 17983 / 187500 := by
          ring
        have hcomb_pos : 0 < ((5243 / 75 : ℚ) - 59 * h) * (h - 41 / 50) ^ 2 +
            (1589 / 7500 : ℚ) * h - 17983 / 187500 := by
          have h1 : 0 ≤ (5243 / 75 : ℚ) - 59 * h := by linarith
          have h2 : 0 ≤ ((5243 / 75 : ℚ) - 59 * h) * (h - 41 / 50) ^ 2 := by positivity
          linarith
        linarith

lemma H_rat_two (x : ℚ) : H_rat 2 x = 2 * x ^ 2 := by
  unfold H_rat
  split_ifs <;> ring

lemma cert3_vertex_strict (l r : ℚ) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    let h := (l + r) / 2
    let d := (l - r) / 2
    l * H_rat 2 r + r * H_rat 2 l + 2 * 17 * h * d ^ 2 <
      4 * ((9 / 5 : ℚ) * h ^ 2 - (19 / 20) * h + 4 / 25) + (4 * 7 - 4 * (9 / 5)) * d ^ 2 := by
  dsimp only
  rw [H_rat_two r, H_rat_two l]
  set h : ℚ := (l + r) / 2
  set d : ℚ := (l - r) / 2
  have hh0 : 0 ≤ h := by dsimp [h]; linarith
  have hh1 : h ≤ 1 := by dsimp [h]; linarith
  have hd_lo : -(1 - h) ≤ d := by dsimp [h, d]; linarith
  have hd_hi : d ≤ 1 - h := by dsimp [h, d]; linarith
  have hid : 4 * ((9 / 5 : ℚ) * h ^ 2 - (19 / 20) * h + 4 / 25) + (4 * 7 - 4 * (9 / 5)) * d ^ 2 -
      (l * (2 * r ^ 2) + r * (2 * l ^ 2) + 2 * 17 * h * d ^ 2) =
      (4 * (1 - h) * (h - 2 / 5) ^ 2 + (1 / 25 : ℚ) * h) + ((104 / 5 : ℚ) - 30 * h) * d ^ 2 := by
    dsimp [h, d]; ring
  suffices hpos : 0 < (4 * (1 - h) * (h - 2 / 5) ^ 2 + (1 / 25 : ℚ) * h) +
      ((104 / 5 : ℚ) - 30 * h) * d ^ 2 by
    linarith [hid]
  by_cases hh_cut : h ≤ 52 / 75
  · have hg : 0 ≤ ((104 / 5 : ℚ) - 30 * h) * d ^ 2 := by
      have hg0 : 0 ≤ (104 / 5 : ℚ) - 30 * h := by linarith
      positivity
    by_cases hh_zero : h = 0
    · rw [hh_zero]; have hd2 : (0 : ℚ) ≤ (104 / 5 : ℚ) * d ^ 2 := by positivity
      norm_num; linarith
    · have hh_pos : 0 < h := lt_of_le_of_ne hh0 (Ne.symm hh_zero)
      have h1 : 0 ≤ 4 * (1 - h) * (h - 2 / 5) ^ 2 := by
        have : 0 ≤ 1 - h := by linarith
        positivity
      linarith
  · have hg_neg : (104 / 5 : ℚ) - 30 * h ≤ 0 := by linarith
    have hd2_le : d ^ 2 ≤ (1 - h) ^ 2 := sq_le_of_neg_le_le hd_lo hd_hi
    have hdrop := neg_mul_sq_le_of_sq_le hg_neg hd2_le
    have hcomb : (4 * (1 - h) * (h - 2 / 5) ^ 2 + (1 / 25 : ℚ) * h) +
        ((104 / 5 : ℚ) - 30 * h) * (1 - h) ^ 2 =
        ((857 / 25 : ℚ) - 34 * h) * (h - 79 / 100) ^ 2 - (91 / 5000 : ℚ) * h + 11463 / 250000 := by
      ring
    have hcomb_pos : 0 < ((857 / 25 : ℚ) - 34 * h) * (h - 79 / 100) ^ 2 -
        (91 / 5000 : ℚ) * h + 11463 / 250000 := by
      have h1 : 0 ≤ (857 / 25 : ℚ) - 34 * h := by linarith
      have h2 : 0 ≤ ((857 / 25 : ℚ) - 34 * h) * (h - 79 / 100) ^ 2 := by positivity
      linarith
    linarith

theorem erdos23_of_3col_balanced_cert1 {n m : ℕ} {V : Type} [Fintype V]
    (hcard : Fintype.card V = 5 * n) (G : SimpleGraph V) (hG : G.CliqueFree 3)
    (col : V → Fin 3) (hcol : ∀ x y, G.Adj x y → col x ≠ col y)
    (hsz : ∀ i : Fin 3, (cls col i).card = m)
    (hE_pos : 0 < G.edgeFinset.card)
    (hcert :
      (2 / 3 : ℚ) * (G.edgeFinset.card : ℚ) ^ 2 +
        ((49 / 50 : ℚ) ^ 2 / 2) * (m : ℚ) ^ 2 * (3 * (m : ℚ) ^ 2 - (G.edgeFinset.card : ℚ)) +
        4 * (-59 / 200 : ℚ) * (m : ℚ) ^ 2 * (G.edgeFinset.card : ℚ) +
        12 * (29 / 1000 : ℚ) * (m : ℚ) ^ 4 +
        25 * (m : ℚ) * ∑ x : V, ((d1 G col x : ℚ) - (d2 G col x : ℚ)) ^ 2 ≤
        2 * (G.edgeFinset.card : ℚ) * ((n : ℚ) ^ 2 + 1)) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ n ^ 2 :=
  erdos23_of_3col_balanced_pos_cert hcard G hG col hcol hsz hE_pos
    (2 / 3) 67 (49 / 50) (-59 / 200) (29 / 1000) 25
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun l r hl0 hl1 hr0 hr1 => by dsimp only; linarith [cert1_vertex_strict l r hl0 hl1 hr0 hr1])
    hcert

theorem erdos23_of_3col_balanced_cert2 {n m : ℕ} {V : Type} [Fintype V]
    (hcard : Fintype.card V = 5 * n) (G : SimpleGraph V) (hG : G.CliqueFree 3)
    (col : V → Fin 3) (hcol : ∀ x y, G.Adj x y → col x ≠ col y)
    (hsz : ∀ i : Fin 3, (cls col i).card = m)
    (hE_pos : 0 < G.edgeFinset.card)
    (hcert :
      (2 / 3 : ℚ) * (G.edgeFinset.card : ℚ) ^ 2 +
        ((29 / 25 : ℚ) ^ 2 / 2) * (m : ℚ) ^ 2 * (3 * (m : ℚ) ^ 2 - (G.edgeFinset.card : ℚ)) +
        4 * (-43 / 100 : ℚ) * (m : ℚ) ^ 2 * (G.edgeFinset.card : ℚ) +
        12 * (27 / 500 : ℚ) * (m : ℚ) ^ 4 +
        (23 / 2 : ℚ) * (m : ℚ) * ∑ x : V, ((d1 G col x : ℚ) - (d2 G col x : ℚ)) ^ 2 ≤
        2 * (G.edgeFinset.card : ℚ) * ((n : ℚ) ^ 2 + 1)) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ n ^ 2 :=
  erdos23_of_3col_balanced_pos_cert hcard G hG col hcol hsz hE_pos
    (4 / 3) (59 / 2) (29 / 25) (-43 / 100) (27 / 500) (23 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun l r hl0 hl1 hr0 hr1 => by dsimp only; linarith [cert2_vertex_strict l r hl0 hl1 hr0 hr1])
    hcert

theorem erdos23_of_3col_balanced_cert3 {n m : ℕ} {V : Type} [Fintype V]
    (hcard : Fintype.card V = 5 * n) (G : SimpleGraph V) (hG : G.CliqueFree 3)
    (col : V → Fin 3) (hcol : ∀ x y, G.Adj x y → col x ≠ col y)
    (hsz : ∀ i : Fin 3, (cls col i).card = m)
    (hE_pos : 0 < G.edgeFinset.card)
    (hcert :
      (2 / 3 : ℚ) * (G.edgeFinset.card : ℚ) ^ 2 +
        ((9 / 5 : ℚ) ^ 2 / 2) * (m : ℚ) ^ 2 * (3 * (m : ℚ) ^ 2 - (G.edgeFinset.card : ℚ)) +
        4 * (-19 / 20 : ℚ) * (m : ℚ) ^ 2 * (G.edgeFinset.card : ℚ) +
        12 * (4 / 25 : ℚ) * (m : ℚ) ^ 4 +
        7 * (m : ℚ) * ∑ x : V, ((d1 G col x : ℚ) - (d2 G col x : ℚ)) ^ 2 ≤
        2 * (G.edgeFinset.card : ℚ) * ((n : ℚ) ^ 2 + 1)) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ n ^ 2 :=
  erdos23_of_3col_balanced_pos_cert hcard G hG col hcol hsz hE_pos
    2 17 (9 / 5) (-19 / 20) (4 / 25) 7
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun l r hl0 hl1 hr0 hr1 => by dsimp only; linarith [cert3_vertex_strict l r hl0 hl1 hr0 hr1])
    hcert

/-- Normalized `L_m(s)` envelope combining Cert1, Cert2, Cert3. -/
theorem erdos23_of_3col_balanced_low_imbalance_envelope {n m : ℕ} {V : Type} [Fintype V]
    (hcard : Fintype.card V = 5 * n) (G : SimpleGraph V) (hG : G.CliqueFree 3)
    (col : V → Fin 3) (hcol : ∀ x y, G.Adj x y → col x ≠ col y)
    (hsz : ∀ i : Fin 3, ((univ : Finset V).filter (fun v => col v = i)).card = m)
    (hE_pos : 0 < G.edgeFinset.card)
    (hm_pos : 0 < m) :
    let s : ℚ := (G.edgeFinset.card : ℚ) / (3 * (m : ℚ) ^ 2)
    let iota : ℚ := (∑ x : V, ((d1 G col x : ℚ) - (d2 G col x : ℚ)) ^ 2) / (m : ℚ) ^ 3
    (iota ≤ (-30000 * s ^ 2 + 35703 * s - 8943) / 125000 + 6 * s / (25 * (m : ℚ) ^ 2) ∨
     iota ≤ (-7500 * s ^ 2 + 11673 * s - 3333) / 14375 + 6 * s / ((23 / 2) * (m : ℚ) ^ 2) ∨
     iota ≤ (-300 * s ^ 2 + 921 * s - 339) / 350 + 6 * s / (7 * (m : ℚ) ^ 2)) →
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ n ^ 2 := by
  have hm_Q : 3 * (m : ℚ) = 5 * (n : ℚ) := by
    have hV : Fintype.card V = 3 * m := card_V_eq_3m col hsz
    have : 3 * m = 5 * n := by omega
    exact_mod_cast this
  have hn_eq : (n : ℚ) ^ 2 = (9 / 25 : ℚ) * (m : ℚ) ^ 2 := by
    have : (n : ℚ) = 3 / 5 * (m : ℚ) := by linarith
    rw [this]; ring
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm_pos.ne'
  have hm_gt : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.2 hm_pos
  have hm4 : (0 : ℚ) < (m : ℚ) ^ 4 := pow_pos hm_gt 4
  intro s iota hcov
  rcases hcov with h1 | h2 | h3
  · apply erdos23_of_3col_balanced_cert1 hcard G hG col hcol hsz hE_pos
    have hm1 : 25 * (m : ℚ) ^ 4 * iota ≤
        25 * (m : ℚ) ^ 4 * ((-30000 * s ^ 2 + 35703 * s - 8943) / 125000 +
          6 * s / (25 * (m : ℚ) ^ 2)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have hrew1 : 25 * (m : ℚ) ^ 4 * iota =
        25 * (m : ℚ) * ∑ x : V, ((d1 G col x : ℚ) - (d2 G col x : ℚ)) ^ 2 := by
      dsimp only [iota]; field_simp [hm0]
    have hrew2 : 25 * (m : ℚ) ^ 4 * ((-30000 * s ^ 2 + 35703 * s - 8943) / 125000 +
          6 * s / (25 * (m : ℚ) ^ 2)) =
        2 * (G.edgeFinset.card : ℚ) * ((n : ℚ) ^ 2 + 1) -
          ((2 / 3 : ℚ) * (G.edgeFinset.card : ℚ) ^ 2 +
            ((49 / 50 : ℚ) ^ 2 / 2) * (m : ℚ) ^ 2 * (3 * (m : ℚ) ^ 2 - (G.edgeFinset.card : ℚ)) +
            4 * (-59 / 200 : ℚ) * (m : ℚ) ^ 2 * (G.edgeFinset.card : ℚ) +
            12 * (29 / 1000 : ℚ) * (m : ℚ) ^ 4) := by
      rw [hn_eq]; dsimp only [s]; field_simp [hm0]; ring
    linarith
  · apply erdos23_of_3col_balanced_cert2 hcard G hG col hcol hsz hE_pos
    have hm2 : (23 / 2 : ℚ) * (m : ℚ) ^ 4 * iota ≤
        (23 / 2 : ℚ) * (m : ℚ) ^ 4 * ((-7500 * s ^ 2 + 11673 * s - 3333) / 14375 +
          6 * s / ((23 / 2) * (m : ℚ) ^ 2)) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have hrew1 : (23 / 2 : ℚ) * (m : ℚ) ^ 4 * iota =
        (23 / 2 : ℚ) * (m : ℚ) * ∑ x : V, ((d1 G col x : ℚ) - (d2 G col x : ℚ)) ^ 2 := by
      dsimp only [iota]; field_simp [hm0]
    have hrew2 : (23 / 2 : ℚ) * (m : ℚ) ^ 4 * ((-7500 * s ^ 2 + 11673 * s - 3333) / 14375 +
          6 * s / ((23 / 2) * (m : ℚ) ^ 2)) =
        2 * (G.edgeFinset.card : ℚ) * ((n : ℚ) ^ 2 + 1) -
          ((2 / 3 : ℚ) * (G.edgeFinset.card : ℚ) ^ 2 +
            ((29 / 25 : ℚ) ^ 2 / 2) * (m : ℚ) ^ 2 * (3 * (m : ℚ) ^ 2 - (G.edgeFinset.card : ℚ)) +
            4 * (-43 / 100 : ℚ) * (m : ℚ) ^ 2 * (G.edgeFinset.card : ℚ) +
            12 * (27 / 500 : ℚ) * (m : ℚ) ^ 4) := by
      rw [hn_eq]; dsimp only [s]; field_simp [hm0]; ring
    linarith
  · apply erdos23_of_3col_balanced_cert3 hcard G hG col hcol hsz hE_pos
    have hm3 : 7 * (m : ℚ) ^ 4 * iota ≤
        7 * (m : ℚ) ^ 4 * ((-300 * s ^ 2 + 921 * s - 339) / 350 +
          6 * s / (7 * (m : ℚ) ^ 2)) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have hrew1 : 7 * (m : ℚ) ^ 4 * iota =
        7 * (m : ℚ) * ∑ x : V, ((d1 G col x : ℚ) - (d2 G col x : ℚ)) ^ 2 := by
      dsimp only [iota]; field_simp [hm0]
    have hrew2 : 7 * (m : ℚ) ^ 4 * ((-300 * s ^ 2 + 921 * s - 339) / 350 +
          6 * s / (7 * (m : ℚ) ^ 2)) =
        2 * (G.edgeFinset.card : ℚ) * ((n : ℚ) ^ 2 + 1) -
          ((2 / 3 : ℚ) * (G.edgeFinset.card : ℚ) ^ 2 +
            ((9 / 5 : ℚ) ^ 2 / 2) * (m : ℚ) ^ 2 * (3 * (m : ℚ) ^ 2 - (G.edgeFinset.card : ℚ)) +
            4 * (-19 / 20 : ℚ) * (m : ℚ) ^ 2 * (G.edgeFinset.card : ℚ) +
            12 * (4 / 25 : ℚ) * (m : ℚ) ^ 4) := by
      rw [hn_eq]; dsimp only [s]; field_simp [hm0]; ring
    linarith

end
end
end Erdos23ThreeColLowImb



namespace Erdos23ThreeColOptHalfNS
section

open SimpleGraph Finset

lemma fin3_distinct : ∀ i : Fin 3, i ≠ i + 1 ∧ i ≠ i + 2 ∧ i + 1 ≠ i + 2 := by decide +kernel
lemma fin3_exhaust : ∀ i x : Fin 3, x = i ∨ x = i + 1 ∨ x = i + 2 := by decide +kernel
lemma fin3_step : ∀ i : Fin 3,
    i + 1 + 1 = i + 2 ∧ i + 2 + 1 = i ∧ i + 1 + 2 = i ∧ i + 2 + 2 = i + 1 := by decide +kernel
lemma univ_fin3 : (univ : Finset (Fin 3)) = {0, 1, 2} := by decide +kernel

lemma sum_fin3 {M : Type*} [AddCommMonoid M] (f : Fin 3 → M) :
    ∑ i : Fin 3, f i = f 0 + f 1 + f 2 := by
  rw [univ_fin3, Finset.sum_insert (by decide +kernel), Finset.sum_insert (by decide +kernel),
      Finset.sum_singleton, add_assoc]

section
open scoped Classical

/-! ## Section 1: Graph primitives and cut helper -/

def disjointBipartiteBound {V : Type} [Fintype V] (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∀ W₁ W₂ : Finset V, Disjoint W₁ W₂ → ∀ b₁ b₂ : V → Bool,
    (∀ x ∈ W₁, ∀ y ∈ W₁, G.Adj x y → b₁ x ≠ b₁ y) →
    (∀ x ∈ W₂, ∀ y ∈ W₂, G.Adj x y → b₂ x ≠ b₂ y) →
    2 * n ^ 2 + 1 + (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ W₁)).card +
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ W₂)).card < G.edgeFinset.card

lemma same_mk {V : Type*} (S : Finset V) (u v : V) :
    (∀ x ∈ s(u, v), ∀ y ∈ s(u, v), (x ∈ S ↔ y ∈ S)) ↔ (u ∈ S ↔ v ∈ S) := by
  simp only [Sym2.mem_iff]
  constructor
  · intro h; exact h u (Or.inl rfl) v (Or.inr rfl)
  · rintro h x (rfl | rfl) y (rfl | rfl) <;> tauto

lemma cut_graph {V : Type} [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧
      (G.edgeFinset \ H.edgeFinset).card =
        (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card := by
  let H : SimpleGraph V :=
    { Adj := fun u v => G.Adj u v ∧ ¬ (u ∈ S ↔ v ∈ S)
      symm := ⟨fun _ _ h => ⟨h.1.symm, fun h' => h.2 h'.symm⟩⟩
      loopless := ⟨fun _ h => h.2 Iff.rfl⟩ }
  have hH : ∀ u v, H.Adj u v ↔ (G.Adj u v ∧ ¬ (u ∈ S ↔ v ∈ S)) := fun _ _ => Iff.rfl
  refine ⟨H, fun u v h => ((hH u v).1 h).1, ?_, ?_⟩
  · refine ⟨Coloring.mk (fun v => if v ∈ S then (0 : Fin 2) else 1) ?_⟩
    intro u v huv
    have hc := ((hH u v).1 huv).2
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv] at hc ⊢
  · congr 1
    ext e
    induction e using Sym2.ind with | _ u v =>
    simp only [Finset.mem_sdiff, Finset.mem_filter, mem_edgeFinset, mem_edgeSet, same_mk, hH]
    tauto

lemma tri {V : Type} {G : SimpleGraph V} (hG : G.CliqueFree 3) {a b c : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) : False :=
  hG {a, b, c} (is3Clique_triple_iff.2 ⟨hab, hac, hbc⟩)

noncomputable def cls {V : Type} [Fintype V] (col : V → Fin 3) (i : Fin 3) : Finset V :=
  (univ : Finset V).filter (fun v => col v = i)

noncomputable def edgeCountBetween {V : Type} [Fintype V] (G : SimpleGraph V)
    (S T : Finset V) : ℕ :=
  ((S ×ˢ T).filter (fun p => G.Adj p.1 p.2)).card

noncomputable def degIn {V : Type} [Fintype V] (G : SimpleGraph V)
    (S : Finset V) (x : V) : ℕ :=
  (S.filter (G.Adj x)).card

noncomputable def d1 {V : Type} [Fintype V] (G : SimpleGraph V) (col : V → Fin 3) (x : V) : ℕ :=
  ((cls col (col x + 1)).filter (G.Adj x)).card

noncomputable def d2 {V : Type} [Fintype V] (G : SimpleGraph V) (col : V → Fin 3) (x : V) : ℕ :=
  ((cls col (col x + 2)).filter (G.Adj x)).card

lemma cls_disjoint {V : Type} [Fintype V] (col : V → Fin 3) {i j : Fin 3} (hij : i ≠ j) :
    Disjoint (cls col i) (cls col j) :=
  Finset.disjoint_filter.2 fun _ _ hi hj => hij (hi.symm.trans hj)

lemma cls_union {V : Type} [Fintype V] (col : V → Fin 3) (i : Fin 3) :
    cls col i ∪ cls col (i + 1) ∪ cls col (i + 2) = univ := by
  ext x
  simp only [cls, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  rcases fin3_exhaust i (col x) with h | h | h
  · left; left; exact h
  · left; right; exact h
  · right; exact h

lemma cls_indep {V : Type} [Fintype V] {G : SimpleGraph V} {col : V → Fin 3}
    (hcol : ∀ x y, G.Adj x y → col x ≠ col y) (i : Fin 3) :
    ∀ x ∈ cls col i, ∀ y ∈ cls col i, ¬ G.Adj x y := by
  intro x hx y hy hxy
  exact hcol x y hxy ((Finset.mem_filter.1 hx).2.trans (Finset.mem_filter.1 hy).2.symm)

lemma neighborFinset_indep {V : Type} [Fintype V] (G : SimpleGraph V)
    (hG : G.CliqueFree 3) (u : V) :
    ∀ x ∈ G.neighborFinset u, ∀ y ∈ G.neighborFinset u, ¬ G.Adj x y := by
  intro x hx y hy hxy
  exact tri hG ((mem_neighborFinset _ _ _).1 hx) ((mem_neighborFinset _ _ _).1 hy) hxy

lemma edgeCountBetween_comm {V : Type} [Fintype V] (G : SimpleGraph V) (S T : Finset V) :
    edgeCountBetween G S T = edgeCountBetween G T S := by
  dsimp only [edgeCountBetween]
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
  · intro p1 _ p2 _ h
    cases p1; cases p2; simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩
  · intro q hq
    rw [Finset.mem_filter, Finset.mem_product] at hq
    exact ⟨(q.2, q.1), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hq.1.2, hq.1.1⟩, hq.2.symm⟩, rfl⟩

lemma edgeCountBetween_union_left {V : Type} [Fintype V] (G : SimpleGraph V)
    (S1 S2 T : Finset V) (hdisj : Disjoint S1 S2) :
    edgeCountBetween G (S1 ∪ S2) T = edgeCountBetween G S1 T + edgeCountBetween G S2 T := by
  dsimp only [edgeCountBetween]
  have hun : ((S1 ∪ S2) ×ˢ T).filter (fun p => G.Adj p.1 p.2) =
      (S1 ×ˢ T).filter (fun p => G.Adj p.1 p.2) ∪
      (S2 ×ˢ T).filter (fun p => G.Adj p.1 p.2) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union]; tauto
  have hdj : Disjoint ((S1 ×ˢ T).filter (fun p => G.Adj p.1 p.2))
      ((S2 ×ˢ T).filter (fun p => G.Adj p.1 p.2)) := by
    refine Finset.disjoint_left.2 fun p hp1 hp2 => ?_
    rw [Finset.mem_filter, Finset.mem_product] at hp1 hp2
    exact Finset.disjoint_left.1 hdisj hp1.1.1 hp2.1.1
  rw [hun, Finset.card_union_of_disjoint hdj]

lemma edgeCountBetween_union_right {V : Type} [Fintype V] (G : SimpleGraph V)
    (S T1 T2 : Finset V) (hdisj : Disjoint T1 T2) :
    edgeCountBetween G S (T1 ∪ T2) = edgeCountBetween G S T1 + edgeCountBetween G S T2 := by
  rw [edgeCountBetween_comm G S (T1 ∪ T2), edgeCountBetween_union_left G T1 T2 S hdisj,
    edgeCountBetween_comm G T1 S, edgeCountBetween_comm G T2 S]

lemma edgeCountBetween_zero_of_indep {V : Type} [Fintype V] (G : SimpleGraph V)
    (S T : Finset V) (h : ∀ x ∈ S, ∀ y ∈ T, ¬ G.Adj x y) :
    edgeCountBetween G S T = 0 := by
  dsimp only [edgeCountBetween]
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp
  rw [Finset.mem_product] at hp
  exact h p.1 hp.1 p.2 hp.2

lemma edgeCountBetween_eq_sum_degIn_left {V : Type} [Fintype V] (G : SimpleGraph V)
    (S T : Finset V) :
    edgeCountBetween G S T = ∑ x ∈ S, degIn G T x := by
  dsimp only [edgeCountBetween, degIn]
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.card_filter]

lemma edgeCountBetween_eq_sum_degIn_right {V : Type} [Fintype V] (G : SimpleGraph V)
    (S T : Finset V) :
    edgeCountBetween G S T = ∑ y ∈ T, degIn G S y := by
  rw [edgeCountBetween_comm, edgeCountBetween_eq_sum_degIn_left]

lemma degIn_union {V : Type} [Fintype V] (G : SimpleGraph V) (S T : Finset V)
    (hST : Disjoint S T) (x : V) :
    degIn G (S ∪ T) x = degIn G S x + degIn G T x := by
  unfold degIn
  have hun : (S ∪ T).filter (G.Adj x) = S.filter (G.Adj x) ∪ T.filter (G.Adj x) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_union]; tauto
  rw [hun, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hST)]

lemma degIn_sdiff {V : Type} [Fintype V] (G : SimpleGraph V) (S T : Finset V)
    (hTS : T ⊆ S) (x : V) :
    degIn G (S \ T) x + degIn G T x = degIn G S x := by
  have hun : (S \ T) ∪ T = S := Finset.sdiff_union_of_subset hTS
  have hdj : Disjoint (S \ T) T := disjoint_sdiff_self_left
  rw [← degIn_union G (S \ T) T hdj x, hun]

lemma degIn_cls_eq_d1 {V : Type} [Fintype V] (G : SimpleGraph V) (col : V → Fin 3)
    {i : Fin 3} {x : V} (hx : x ∈ cls col i) :
    degIn G (cls col (i + 1)) x = d1 G col x := by
  unfold degIn d1
  rw [(Finset.mem_filter.1 hx).2]

lemma degIn_cls_eq_d2 {V : Type} [Fintype V] (G : SimpleGraph V) (col : V → Fin 3)
    {i : Fin 3} {x : V} (hx : x ∈ cls col i) :
    degIn G (cls col (i + 2)) x = d2 G col x := by
  unfold degIn d2
  rw [(Finset.mem_filter.1 hx).2]

lemma edgeCountBetween_eq_filter_union {V : Type} [Fintype V] (G : SimpleGraph V)
    (S0 S1 : Finset V) (h01 : Disjoint S0 S1)
    (hi0 : ∀ x ∈ S0, ∀ y ∈ S0, ¬ G.Adj x y)
    (hi1 : ∀ x ∈ S1, ∀ y ∈ S1, ¬ G.Adj x y) :
    edgeCountBetween G S0 S1 =
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ S0 ∪ S1)).card := by
  dsimp only [edgeCountBetween]
  refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_product] at hp
    refine Finset.mem_filter.2 ⟨?_, ?_⟩
    · rw [mem_edgeFinset, mem_edgeSet]; exact hp.2
    · intro x hx
      rcases Sym2.mem_iff.1 hx with rfl | rfl
      · exact Finset.mem_union_left _ hp.1.1
      · exact Finset.mem_union_right _ hp.1.2
  · intro p1 hp1 p2 hp2 heq
    rw [Finset.mem_filter, Finset.mem_product] at hp1 hp2
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exfalso
      have hx : p1.1 ∈ S1 := h1 ▸ hp2.1.2
      exact Finset.disjoint_left.1 h01 hp1.1.1 hx
  · intro e he
    induction e using Sym2.ind with | h a b =>
    rw [Finset.mem_filter, mem_edgeFinset, mem_edgeSet] at he
    have hadj : G.Adj a b := he.1
    have ha : a ∈ S0 ∪ S1 := he.2 a (Sym2.mem_mk_left a b)
    have hb : b ∈ S0 ∪ S1 := he.2 b (Sym2.mem_mk_right a b)
    rcases Finset.mem_union.1 ha with ha0 | ha1 <;>
      rcases Finset.mem_union.1 hb with hb0 | hb1
    · exact (hi0 a ha0 b hb0 hadj).elim
    · exact ⟨(a, b), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ha0, hb1⟩, hadj⟩, rfl⟩
    · exact ⟨(b, a), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hb0, ha1⟩, hadj.symm⟩,
        Sym2.eq_swap⟩
    · exact (hi1 a ha1 b hb1 hadj).elim

lemma edgeFinset_card_three_part {V : Type} [Fintype V] (G : SimpleGraph V) (A B C : Finset V)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (huniv : A ∪ B ∪ C = univ)
    (hAi : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (hBi : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y)
    (hCi : ∀ x ∈ C, ∀ y ∈ C, ¬ G.Adj x y) :
    G.edgeFinset.card = edgeCountBetween G A B + edgeCountBetween G B C + edgeCountBetween G C A := by
  let mkE (P Q : Finset V) := (P ×ˢ Q).filter (fun p => G.Adj p.1 p.2)
  have hbij (P Q : Finset V) (hPQ : Disjoint P Q) :
      (G.edgeFinset.filter (fun e => ∃ a ∈ P, ∃ b ∈ Q, e = s(a, b))).card = edgeCountBetween G P Q := by
    dsimp only [edgeCountBetween]
    symm
    refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product] at hp
      exact Finset.mem_filter.2 ⟨mem_edgeFinset.2 hp.2, p.1, hp.1.1, p.2, hp.1.2, rfl⟩
    · intro p1 hp1 p2 hp2 h
      rw [Finset.mem_filter, Finset.mem_product] at hp1 hp2
      rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · exfalso
        have hx : p1.1 ∈ Q := h1 ▸ hp2.1.2
        exact Finset.disjoint_left.1 hPQ hp1.1.1 hx
    · intro e he
      rw [Finset.mem_filter] at he
      rcases he with ⟨heE, a, ha, b, hb, rfl⟩
      exact ⟨(a, b), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ha, hb⟩, mem_edgeFinset.1 heE⟩, rfl⟩
  let EAB := G.edgeFinset.filter (fun e => ∃ a ∈ A, ∃ b ∈ B, e = s(a, b))
  let EBC := G.edgeFinset.filter (fun e => ∃ b ∈ B, ∃ c ∈ C, e = s(b, c))
  let ECA := G.edgeFinset.filter (fun e => ∃ c ∈ C, ∃ a ∈ A, e = s(c, a))
  have hun : G.edgeFinset = EAB ∪ EBC ∪ ECA := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    simp only [EAB, EBC, ECA, Finset.mem_union, Finset.mem_filter, mem_edgeFinset, mem_edgeSet]
    constructor
    · intro huv
      have hu : u ∈ A ∪ B ∪ C := huniv.symm ▸ Finset.mem_univ u
      have hv : v ∈ A ∪ B ∪ C := huniv.symm ▸ Finset.mem_univ v
      simp only [Finset.mem_union] at hu hv
      rcases hu with (hu | hu) | hu <;> rcases hv with (hv | hv) | hv
      · exact absurd huv (hAi u hu v hv)
      · left; left; exact ⟨huv, u, hu, v, hv, rfl⟩
      · right; exact ⟨huv, v, hv, u, hu, Sym2.eq_swap⟩
      · left; left; exact ⟨huv, v, hv, u, hu, Sym2.eq_swap⟩
      · exact absurd huv (hBi u hu v hv)
      · left; right; exact ⟨huv, u, hu, v, hv, rfl⟩
      · right; exact ⟨huv, u, hu, v, hv, rfl⟩
      · left; right; exact ⟨huv, v, hv, u, hu, Sym2.eq_swap⟩
      · exact absurd huv (hCi u hu v hv)
    · rintro ((⟨huv, _⟩ | ⟨huv, _⟩) | ⟨huv, _⟩) <;> exact huv
  have hd_pair (P1 Q1 P2 Q2 : Finset V) (h1 : Disjoint P1 P2 ∧ Disjoint P1 Q2 ∨ Disjoint Q1 P2 ∧ Disjoint Q1 Q2) :
      Disjoint (G.edgeFinset.filter (fun e => ∃ a ∈ P1, ∃ b ∈ Q1, e = s(a, b)))
        (G.edgeFinset.filter (fun e => ∃ a ∈ P2, ∃ b ∈ Q2, e = s(a, b))) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨_, a1, ha1, b1, hb1, rfl⟩ := Finset.mem_filter.1 he1
    obtain ⟨_, a2, ha2, b2, hb2, heq⟩ := Finset.mem_filter.1 he2
    rw [Sym2.eq_iff] at heq
    rcases h1 with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact Finset.disjoint_left.1 hp ha1 ha2
      · exact Finset.disjoint_left.1 hq ha1 hb2
    · rcases heq with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact Finset.disjoint_left.1 hq hb1 hb2
      · exact Finset.disjoint_left.1 hp hb1 ha2
  have hd1 : Disjoint EAB EBC := hd_pair A B B C (Or.inl ⟨hAB, hAC⟩)
  have hd2 : Disjoint EAB ECA := hd_pair A B C A (Or.inr ⟨hBC, hAB.symm⟩)
  have hd3 : Disjoint EBC ECA := hd_pair B C C A (Or.inl ⟨hBC, hAB.symm⟩)
  rw [hun, Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨hd2, hd3⟩),
      Finset.card_union_of_disjoint hd1, hbij A B hAB, hbij B C hBC, hbij C A hAC.symm]

lemma edgeFinset_card_five_part {V : Type} [Fintype V] (G : SimpleGraph V)
    (P0 P1 P2 P3 P4 : Finset V)
    (h01 : Disjoint P0 P1) (h02 : Disjoint P0 P2) (h03 : Disjoint P0 P3) (h04 : Disjoint P0 P4)
    (h12 : Disjoint P1 P2) (h13 : Disjoint P1 P3) (h14 : Disjoint P1 P4)
    (h23 : Disjoint P2 P3) (h24 : Disjoint P2 P4) (h34 : Disjoint P3 P4)
    (huniv : P0 ∪ P1 ∪ P2 ∪ P3 ∪ P4 = univ)
    (hi0 : ∀ x ∈ P0, ∀ y ∈ P0, ¬ G.Adj x y)
    (hi1 : ∀ x ∈ P1, ∀ y ∈ P1, ¬ G.Adj x y)
    (hi2 : ∀ x ∈ P2, ∀ y ∈ P2, ¬ G.Adj x y)
    (hi3 : ∀ x ∈ P3, ∀ y ∈ P3, ¬ G.Adj x y)
    (hi4 : ∀ x ∈ P4, ∀ y ∈ P4, ¬ G.Adj x y) :
    G.edgeFinset.card =
      edgeCountBetween G P0 P1 + edgeCountBetween G P0 P2 + edgeCountBetween G P0 P3 +
      edgeCountBetween G P0 P4 + edgeCountBetween G P1 P2 + edgeCountBetween G P1 P3 +
      edgeCountBetween G P1 P4 + edgeCountBetween G P2 P3 + edgeCountBetween G P2 P4 +
      edgeCountBetween G P3 P4 := by
  have hS01 : Disjoint P0 (P1 ∪ P2 ∪ P3 ∪ P4) :=
    Finset.disjoint_union_right.2 ⟨Finset.disjoint_union_right.2 ⟨Finset.disjoint_union_right.2 ⟨h01, h02⟩, h03⟩, h04⟩
  have hbij (S T : Finset V) (hST : Disjoint S T) :
      (G.edgeFinset.filter (fun e => ∃ a ∈ S, ∃ b ∈ T, e = s(a, b))).card = edgeCountBetween G S T := by
    dsimp only [edgeCountBetween]; symm
    refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
    · intro p hp; rw [Finset.mem_filter, Finset.mem_product] at hp
      exact Finset.mem_filter.2 ⟨mem_edgeFinset.2 hp.2, p.1, hp.1.1, p.2, hp.1.2, rfl⟩
    · intro p1 hp1 p2 hp2 h; rw [Finset.mem_filter, Finset.mem_product] at hp1 hp2
      rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · exfalso; exact Finset.disjoint_left.1 hST hp1.1.1 (h1 ▸ hp2.1.2)
    · intro e he; rw [Finset.mem_filter] at he; rcases he with ⟨heE, a, ha, b, hb, rfl⟩
      exact ⟨(a, b), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ha, hb⟩, mem_edgeFinset.1 heE⟩, rfl⟩
  let E_of (S T : Finset V) := G.edgeFinset.filter (fun e => ∃ a ∈ S, ∃ b ∈ T, e = s(a, b))
  have hd_pair (A1 B1 A2 B2 : Finset V)
      (h : (Disjoint A1 A2 ∧ Disjoint A1 B2) ∨ (Disjoint B1 A2 ∧ Disjoint B1 B2)) :
      Disjoint (E_of A1 B1) (E_of A2 B2) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨_, a1, ha1, b1, hb1, rfl⟩ := Finset.mem_filter.1 he1
    obtain ⟨_, a2, ha2, b2, hb2, heq⟩ := Finset.mem_filter.1 he2
    rw [Sym2.eq_iff] at heq
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact Finset.disjoint_left.1 ha ha1 ha2
      · exact Finset.disjoint_left.1 hb ha1 hb2
    · rcases heq with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact Finset.disjoint_left.1 hb hb1 hb2
      · exact Finset.disjoint_left.1 ha hb1 ha2
  have hun : G.edgeFinset =
      E_of P0 P1 ∪ E_of P0 P2 ∪ E_of P0 P3 ∪ E_of P0 P4 ∪ E_of P1 P2 ∪
      E_of P1 P3 ∪ E_of P1 P4 ∪ E_of P2 P3 ∪ E_of P2 P4 ∪ E_of P3 P4 := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    simp only [E_of, Finset.mem_union, Finset.mem_filter, mem_edgeFinset, mem_edgeSet]
    constructor
    · intro huv
      have hu : u ∈ P0 ∪ P1 ∪ P2 ∪ P3 ∪ P4 := huniv.symm ▸ Finset.mem_univ u
      have hv : v ∈ P0 ∪ P1 ∪ P2 ∪ P3 ∪ P4 := huniv.symm ▸ Finset.mem_univ v
      simp only [Finset.mem_union] at hu hv
      rcases hu with (((hu | hu) | hu) | hu) | hu <;>
        rcases hv with (((hv | hv) | hv) | hv) | hv
      · exact absurd huv (hi0 u hu v hv)
      · left; left; left; left; left; left; left; left; left; exact ⟨huv, u, hu, v, hv, rfl⟩
      · left; left; left; left; left; left; left; left; right; exact ⟨huv, u, hu, v, hv, rfl⟩
      · left; left; left; left; left; left; left; right; exact ⟨huv, u, hu, v, hv, rfl⟩
      · left; left; left; left; left; left; right; exact ⟨huv, u, hu, v, hv, rfl⟩
      · left; left; left; left; left; left; left; left; left; exact ⟨huv, v, hv, u, hu, Sym2.eq_swap⟩
      · exact absurd huv (hi1 u hu v hv)
      · left; left; left; left; left; right; exact ⟨huv, u, hu, v, hv, rfl⟩
      · left; left; left; left; right; exact ⟨huv, u, hu, v, hv, rfl⟩
      · left; left; left; right; exact ⟨huv, u, hu, v, hv, rfl⟩
      · left; left; left; left; left; left; left; left; right; exact ⟨huv, v, hv, u, hu, Sym2.eq_swap⟩
      · left; left; left; left; left; right; exact ⟨huv, v, hv, u, hu, Sym2.eq_swap⟩
      · exact absurd huv (hi2 u hu v hv)
      · left; left; right; exact ⟨huv, u, hu, v, hv, rfl⟩
      · left; right; exact ⟨huv, u, hu, v, hv, rfl⟩
      · left; left; left; left; left; left; left; right; exact ⟨huv, v, hv, u, hu, Sym2.eq_swap⟩
      · left; left; left; left; right; exact ⟨huv, v, hv, u, hu, Sym2.eq_swap⟩
      · left; left; right; exact ⟨huv, v, hv, u, hu, Sym2.eq_swap⟩
      · exact absurd huv (hi3 u hu v hv)
      · right; exact ⟨huv, u, hu, v, hv, rfl⟩
      · left; left; left; left; left; left; right; exact ⟨huv, v, hv, u, hu, Sym2.eq_swap⟩
      · left; left; left; right; exact ⟨huv, v, hv, u, hu, Sym2.eq_swap⟩
      · left; right; exact ⟨huv, v, hv, u, hu, Sym2.eq_swap⟩
      · right; exact ⟨huv, v, hv, u, hu, Sym2.eq_swap⟩
      · exact absurd huv (hi4 u hu v hv)
    · rintro (((((((((⟨huv, _⟩ | ⟨huv, _⟩) | ⟨huv, _⟩) | ⟨huv, _⟩) | ⟨huv, _⟩) |
        ⟨huv, _⟩) | ⟨huv, _⟩) | ⟨huv, _⟩) | ⟨huv, _⟩) | ⟨huv, _⟩) <;> exact huv
  have d01_02 : Disjoint (E_of P0 P1) (E_of P0 P2) := hd_pair _ _ _ _ (Or.inr ⟨h01.symm, h12⟩)
  have d012_03 : Disjoint (E_of P0 P1 ∪ E_of P0 P2) (E_of P0 P3) :=
    Finset.disjoint_union_left.2
      ⟨hd_pair _ _ _ _ (Or.inr ⟨h01.symm, h13⟩), hd_pair _ _ _ _ (Or.inr ⟨h02.symm, h23⟩)⟩
  have d0123_04 : Disjoint (E_of P0 P1 ∪ E_of P0 P2 ∪ E_of P0 P3) (E_of P0 P4) :=
    Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2
      ⟨hd_pair _ _ _ _ (Or.inr ⟨h01.symm, h14⟩), hd_pair _ _ _ _ (Or.inr ⟨h02.symm, h24⟩)⟩,
      hd_pair _ _ _ _ (Or.inr ⟨h03.symm, h34⟩)⟩
  have d0_12 : Disjoint (E_of P0 P1 ∪ E_of P0 P2 ∪ E_of P0 P3 ∪ E_of P0 P4) (E_of P1 P2) :=
    Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2
      ⟨hd_pair _ _ _ _ (Or.inl ⟨h01, h02⟩), hd_pair _ _ _ _ (Or.inl ⟨h01, h02⟩)⟩,
      hd_pair _ _ _ _ (Or.inl ⟨h01, h02⟩)⟩, hd_pair _ _ _ _ (Or.inl ⟨h01, h02⟩)⟩
  have d1_13 : Disjoint (E_of P0 P1 ∪ E_of P0 P2 ∪ E_of P0 P3 ∪ E_of P0 P4 ∪ E_of P1 P2) (E_of P1 P3) :=
    Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2
      ⟨Finset.disjoint_union_left.2
        ⟨hd_pair _ _ _ _ (Or.inl ⟨h01, h03⟩), hd_pair _ _ _ _ (Or.inl ⟨h01, h03⟩)⟩,
        hd_pair _ _ _ _ (Or.inl ⟨h01, h03⟩)⟩, hd_pair _ _ _ _ (Or.inl ⟨h01, h03⟩)⟩,
      hd_pair _ _ _ _ (Or.inr ⟨h12.symm, h23⟩)⟩
  have d2_14 : Disjoint (E_of P0 P1 ∪ E_of P0 P2 ∪ E_of P0 P3 ∪ E_of P0 P4 ∪ E_of P1 P2 ∪ E_of P1 P3) (E_of P1 P4) :=
    Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2
      ⟨Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2
        ⟨hd_pair _ _ _ _ (Or.inl ⟨h01, h04⟩), hd_pair _ _ _ _ (Or.inl ⟨h01, h04⟩)⟩,
        hd_pair _ _ _ _ (Or.inl ⟨h01, h04⟩)⟩, hd_pair _ _ _ _ (Or.inl ⟨h01, h04⟩)⟩,
      hd_pair _ _ _ _ (Or.inr ⟨h12.symm, h24⟩)⟩, hd_pair _ _ _ _ (Or.inr ⟨h13.symm, h34⟩)⟩
  have d3_23 : Disjoint (E_of P0 P1 ∪ E_of P0 P2 ∪ E_of P0 P3 ∪ E_of P0 P4 ∪ E_of P1 P2 ∪ E_of P1 P3 ∪ E_of P1 P4) (E_of P2 P3) :=
    Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2
      ⟨Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2
        ⟨hd_pair _ _ _ _ (Or.inl ⟨h02, h03⟩), hd_pair _ _ _ _ (Or.inl ⟨h02, h03⟩)⟩,
        hd_pair _ _ _ _ (Or.inl ⟨h02, h03⟩)⟩, hd_pair _ _ _ _ (Or.inl ⟨h02, h03⟩)⟩,
      hd_pair _ _ _ _ (Or.inl ⟨h12, h13⟩)⟩, hd_pair _ _ _ _ (Or.inl ⟨h12, h13⟩)⟩,
      hd_pair _ _ _ _ (Or.inl ⟨h12, h13⟩)⟩
  have d4_24 : Disjoint (E_of P0 P1 ∪ E_of P0 P2 ∪ E_of P0 P3 ∪ E_of P0 P4 ∪ E_of P1 P2 ∪ E_of P1 P3 ∪ E_of P1 P4 ∪ E_of P2 P3) (E_of P2 P4) :=
    Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2
      ⟨Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2
      ⟨Finset.disjoint_union_left.2
        ⟨hd_pair _ _ _ _ (Or.inl ⟨h02, h04⟩), hd_pair _ _ _ _ (Or.inl ⟨h02, h04⟩)⟩,
        hd_pair _ _ _ _ (Or.inl ⟨h02, h04⟩)⟩, hd_pair _ _ _ _ (Or.inl ⟨h02, h04⟩)⟩,
      hd_pair _ _ _ _ (Or.inl ⟨h12, h14⟩)⟩, hd_pair _ _ _ _ (Or.inl ⟨h12, h14⟩)⟩,
      hd_pair _ _ _ _ (Or.inl ⟨h12, h14⟩)⟩, hd_pair _ _ _ _ (Or.inr ⟨h23.symm, h34⟩)⟩
  have d5_34 : Disjoint (E_of P0 P1 ∪ E_of P0 P2 ∪ E_of P0 P3 ∪ E_of P0 P4 ∪ E_of P1 P2 ∪ E_of P1 P3 ∪ E_of P1 P4 ∪ E_of P2 P3 ∪ E_of P2 P4) (E_of P3 P4) :=
    Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2
      ⟨Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2
      ⟨Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2
        ⟨hd_pair _ _ _ _ (Or.inl ⟨h03, h04⟩), hd_pair _ _ _ _ (Or.inl ⟨h03, h04⟩)⟩,
        hd_pair _ _ _ _ (Or.inl ⟨h03, h04⟩)⟩, hd_pair _ _ _ _ (Or.inl ⟨h03, h04⟩)⟩,
      hd_pair _ _ _ _ (Or.inl ⟨h13, h14⟩)⟩, hd_pair _ _ _ _ (Or.inl ⟨h13, h14⟩)⟩,
      hd_pair _ _ _ _ (Or.inl ⟨h13, h14⟩)⟩, hd_pair _ _ _ _ (Or.inl ⟨h23, h24⟩)⟩,
      hd_pair _ _ _ _ (Or.inl ⟨h23, h24⟩)⟩
  rw [hun, Finset.card_union_of_disjoint d5_34, Finset.card_union_of_disjoint d4_24,
      Finset.card_union_of_disjoint d3_23, Finset.card_union_of_disjoint d2_14,
      Finset.card_union_of_disjoint d1_13, Finset.card_union_of_disjoint d0_12,
      Finset.card_union_of_disjoint d0123_04, Finset.card_union_of_disjoint d012_03,
      Finset.card_union_of_disjoint d01_02,
      hbij P0 P1 h01, hbij P0 P2 h02, hbij P0 P3 h03, hbij P0 P4 h04,
      hbij P1 P2 h12, hbij P1 P3 h13, hbij P1 P4 h14, hbij P2 P3 h23, hbij P2 P4 h24, hbij P3 P4 h34]

lemma greedy_cut_card_eq {V : Type} [Fintype V] (G : SimpleGraph V) (S0 S1 C : Finset V)
    (h01 : Disjoint S0 S1) (h0C : Disjoint S0 C) (h1C : Disjoint S1 C)
    (huniv : S0 ∪ S1 ∪ C = univ)
    (hCi : ∀ x ∈ C, ∀ y ∈ C, ¬ G.Adj x y) :
    let S := S0 ∪ C.filter (fun z => degIn G S0 z ≤ degIn G S1 z)
    (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card =
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ S0)).card +
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ S1)).card +
      ∑ z ∈ C, min (degIn G S0 z) (degIn G S1 z) := by
  intro S
  let C0 := C.filter (fun z => degIn G S0 z ≤ degIn G S1 z)
  let C1 := C \ C0
  have hC0_sub : C0 ⊆ C := Finset.filter_subset _ _
  have hC1_sub : C1 ⊆ C := Finset.sdiff_subset
  have hC01 : Disjoint C0 C1 := disjoint_sdiff_self_right
  have hS0_C0 : Disjoint S0 C0 := Finset.disjoint_of_subset_right hC0_sub h0C
  have hS1_C1 : Disjoint S1 C1 := Finset.disjoint_of_subset_right hC1_sub h1C
  have hS0_C1 : Disjoint S0 C1 := Finset.disjoint_of_subset_right hC1_sub h0C
  have hS1_C0 : Disjoint S1 C0 := Finset.disjoint_of_subset_right hC0_sub h1C
  have hS_eq : S = S0 ∪ C0 := rfl
  have hSc_eq : univ \ S = S1 ∪ C1 := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, hS_eq, Finset.mem_union,
      C1, C0, Finset.mem_filter]
    have hx : x ∈ S0 ∪ S1 ∪ C := huniv.symm ▸ Finset.mem_univ x
    simp only [Finset.mem_union] at hx
    constructor
    · intro hnot
      rcases hx with (hx0 | hx1) | hxC
      · exact (hnot (Or.inl hx0)).elim
      · left; exact hx1
      · right; exact ⟨hxC, fun h => hnot (Or.inr h)⟩
    · rintro (hx1 | ⟨hxC, hnot⟩) (hx0 | hxC0)
      · exact Finset.disjoint_left.1 h01 hx0 hx1
      · exact Finset.disjoint_left.1 h1C hx1 hxC0.1
      · exact Finset.disjoint_left.1 h0C hx0 hxC
      · exact hnot hxC0
  have hE_split : (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card =
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ S)).card +
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ univ \ S)).card := by
    let ES := G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ S)
    let ESc := G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ univ \ S)
    have hun : G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S)) = ES ∪ ESc := by
      ext e
      induction e using Sym2.ind with | _ u v =>
      simp only [ES, ESc, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff,
        Finset.mem_univ, true_and, Sym2.mem_iff]
      constructor
      · intro ⟨he, hiff⟩
        by_cases hu : u ∈ S
        · left; refine ⟨he, fun x hx => ?_⟩
          rcases hx with rfl | rfl <;> [exact hu; exact (hiff u (Or.inl rfl) _ (Or.inr rfl)).1 hu]
        · right; refine ⟨he, fun x hx => ?_⟩
          rcases hx with rfl | rfl <;> [exact hu; exact fun hv => hu ((hiff u (Or.inl rfl) _ (Or.inr rfl)).2 hv)]
      · rintro (⟨he, h⟩ | ⟨he, h⟩)
        · exact ⟨he, fun x hx y hy => by
            have hu := h u (Or.inl rfl)
            have hv := h v (Or.inr rfl)
            rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> tauto⟩
        · exact ⟨he, fun x hx y hy => by
            have hu := h u (Or.inl rfl)
            have hv := h v (Or.inr rfl)
            rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> tauto⟩
    have hdj : Disjoint ES ESc := by
      refine Finset.disjoint_left.2 fun e he1 he2 => ?_
      induction e using Sym2.ind with | _ u v =>
      have hu1 := (Finset.mem_filter.1 he1).2 u (Sym2.mem_mk_left u v)
      have hu2 := (Finset.mem_filter.1 he2).2 u (Sym2.mem_mk_left u v)
      exact (Finset.mem_sdiff.1 hu2).2 hu1
    rw [hun, Finset.card_union_of_disjoint hdj]
  have hpart (P Q : Finset V) (hPQ : Disjoint P Q) (hQi : ∀ x ∈ Q, ∀ y ∈ Q, ¬ G.Adj x y) :
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ P ∪ Q)).card =
        (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ P)).card + edgeCountBetween G Q P := by
    let EP := G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ P)
    let EPQ := (Q ×ˢ P).filter (fun p => G.Adj p.1 p.2)
    let Ecross := EPQ.image (fun p => s(p.1, p.2))
    have hun : G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ P ∪ Q) = EP ∪ Ecross := by
      ext e
      induction e using Sym2.ind with | _ u v =>
      simp only [EP, Ecross, EPQ, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
        Finset.mem_product, mem_edgeFinset, mem_edgeSet, Sym2.mem_iff]
      constructor
      · intro ⟨huv, hmem⟩
        have hu := hmem u (Or.inl rfl)
        have hv := hmem v (Or.inr rfl)
        rcases hu with huP | huQ <;> rcases hv with hvP | hvQ
        · left; refine ⟨huv, fun x hx => ?_⟩
          rcases hx with rfl | rfl <;> assumption
        · right; exact ⟨(v, u), ⟨⟨hvQ, huP⟩, huv.symm⟩, Sym2.eq_swap⟩
        · right; exact ⟨(u, v), ⟨⟨huQ, hvP⟩, huv⟩, rfl⟩
        · exact absurd huv (hQi u huQ v hvQ)
      · rintro (⟨huv, hmem⟩ | ⟨p, ⟨⟨hp1, hp2⟩, hadj⟩, heq⟩)
        · exact ⟨huv, fun x hx => Or.inl (hmem x hx)⟩
        · have huv : G.Adj u v := by
            have he' : s(p.1, p.2) ∈ G.edgeFinset := mem_edgeFinset.2 hadj
            rw [heq] at he'
            exact mem_edgeFinset.1 he'
          refine ⟨huv, fun x hx => ?_⟩
          have hx' : x ∈ s(p.1, p.2) := by rw [heq]; exact Sym2.mem_iff.2 hx
          rcases Sym2.mem_iff.1 hx' with rfl | rfl
          · exact Or.inr hp1
          · exact Or.inl hp2
    have hdj : Disjoint EP Ecross := by
      refine Finset.disjoint_left.2 fun e he1 he2 => ?_
      obtain ⟨_, hmem⟩ := Finset.mem_filter.1 he1
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 he2
      rw [Finset.mem_filter, Finset.mem_product] at hp
      have hp1 : p.1 ∈ Q := hp.1.1
      have hp1' : p.1 ∈ P := hmem p.1 (Sym2.mem_mk_left p.1 p.2)
      exact Finset.disjoint_left.1 hPQ hp1' hp1
    have hinj : Set.InjOn (fun p : V × V => s(p.1, p.2)) ↑EPQ := by
      intro p1 hp1 p2 hp2 heq
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp1 hp2
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · exfalso
        exact Finset.disjoint_left.1 hPQ (h1 ▸ hp2.1.2) hp1.1.1
    rw [hun, Finset.card_union_of_disjoint hdj, Finset.card_image_of_injOn hinj]
    rfl
  have hS_part := hpart S0 C0 hS0_C0 (fun x hx y hy => hCi x (hC0_sub hx) y (hC0_sub hy))
  have hSc_part := hpart S1 C1 hS1_C1 (fun x hx y hy => hCi x (hC1_sub hx) y (hC1_sub hy))
  rw [hS_eq] at hE_split
  rw [hSc_eq] at hE_split
  rw [hE_split, hS_part, hSc_part, edgeCountBetween_eq_sum_degIn_left, edgeCountBetween_eq_sum_degIn_left]
  have hmin0 : ∑ z ∈ C0, degIn G S0 z = ∑ z ∈ C0, min (degIn G S0 z) (degIn G S1 z) := by
    refine Finset.sum_congr rfl fun z hz => ?_
    exact (min_eq_left (Finset.mem_filter.1 hz).2).symm
  have hmin1 : ∑ z ∈ C1, degIn G S1 z = ∑ z ∈ C1, min (degIn G S0 z) (degIn G S1 z) := by
    refine Finset.sum_congr rfl fun z hz => ?_
    have hnot : ¬ (degIn G S0 z ≤ degIn G S1 z) := fun h =>
      (Finset.mem_sdiff.1 hz).2 (Finset.mem_filter.2 ⟨hC1_sub hz, h⟩)
    exact (min_eq_right (le_of_lt (lt_of_not_ge hnot))).symm
  have hC_sum : ∑ z ∈ C0, min (degIn G S0 z) (degIn G S1 z) +
      ∑ z ∈ C1, min (degIn G S0 z) (degIn G S1 z) =
      ∑ z ∈ C, min (degIn G S0 z) (degIn G S1 z) := by
    have hunC : C0 ∪ C1 = C := Finset.union_sdiff_of_subset hC0_sub
    rw [← Finset.sum_union hC01, hunC]
  rw [hmin0, hmin1]
  omega

lemma disjoint_bipartite_four_sides {V : Type} [Fintype V] (G : SimpleGraph V) (n : ℕ)
    (hblocks : disjointBipartiteBound G n)
    (S0 S1 S2 S3 : Finset V)
    (h01 : Disjoint S0 S1) (h23 : Disjoint S2 S3)
    (hd : Disjoint (S0 ∪ S1) (S2 ∪ S3))
    (hi0 : ∀ x ∈ S0, ∀ y ∈ S0, ¬ G.Adj x y)
    (hi1 : ∀ x ∈ S1, ∀ y ∈ S1, ¬ G.Adj x y)
    (hi2 : ∀ x ∈ S2, ∀ y ∈ S2, ¬ G.Adj x y)
    (hi3 : ∀ x ∈ S3, ∀ y ∈ S3, ¬ G.Adj x y) :
    2 * n ^ 2 + 1 + edgeCountBetween G S0 S1 + edgeCountBetween G S2 S3 <
      G.edgeFinset.card := by
  let b1 : V → Bool := fun x => decide (x ∈ S0)
  let b2 : V → Bool := fun x => decide (x ∈ S2)
  have hb1 : ∀ x ∈ S0 ∪ S1, ∀ y ∈ S0 ∪ S1, G.Adj x y → b1 x ≠ b1 y := by
    intro x hx y hy hxy
    rcases Finset.mem_union.1 hx with hx0 | hx1 <;>
      rcases Finset.mem_union.1 hy with hy0 | hy1
    · exact (hi0 x hx0 y hy0 hxy).elim
    · have hy0 : y ∉ S0 := fun h => Finset.disjoint_left.1 h01 h hy1
      simp [b1, hx0, hy0]
    · have hx0 : x ∉ S0 := fun h => Finset.disjoint_left.1 h01 h hx1
      simp [b1, hx0, hy0]
    · exact (hi1 x hx1 y hy1 hxy).elim
  have hb2 : ∀ x ∈ S2 ∪ S3, ∀ y ∈ S2 ∪ S3, G.Adj x y → b2 x ≠ b2 y := by
    intro x hx y hy hxy
    rcases Finset.mem_union.1 hx with hx2 | hx3 <;>
      rcases Finset.mem_union.1 hy with hy2 | hy3
    · exact (hi2 x hx2 y hy2 hxy).elim
    · have hy2 : y ∉ S2 := fun h => Finset.disjoint_left.1 h23 h hy3
      simp [b2, hx2, hy2]
    · have hx2 : x ∉ S2 := fun h => Finset.disjoint_left.1 h23 h hx3
      simp [b2, hx2, hy2]
    · exact (hi3 x hx3 y hy3 hxy).elim
  have hmain := hblocks (S0 ∪ S1) (S2 ∪ S3) hd b1 b2 hb1 hb2
  rw [← edgeCountBetween_eq_filter_union G S0 S1 h01 hi0 hi1,
      ← edgeCountBetween_eq_filter_union G S2 S3 h23 hi2 hi3] at hmain
  exact hmain

/-! ## Section 2: 3-choice L1 bound and 1-pass greedy flip -/

lemma sum_univ_eq_sum_fin3_cls_Z {V : Type} [Fintype V] (col : V → Fin 3) (f : V → ℤ) :
    ∑ x : V, f x = ∑ i : Fin 3, ∑ x ∈ cls col i, f x := by
  have h0 := cls_union col 0
  have h01 := cls_disjoint col (fin3_distinct 0).1
  have h02 := cls_disjoint col (fin3_distinct 0).2.1
  have h12 := cls_disjoint col (fin3_distinct 0).2.2
  rw [← h0, Finset.sum_union (Finset.disjoint_union_left.2 ⟨h02, h12⟩),
      Finset.sum_union h01, sum_fin3]
  rfl

lemma sum_d1_eq_E_nat {V : Type} [Fintype V] (G : SimpleGraph V) (col : V → Fin 3)
    (hcol : ∀ x y, G.Adj x y → col x ≠ col y) :
    ∑ x : V, d1 G col x = G.edgeFinset.card := by
  have hE := edgeFinset_card_three_part G (cls col 0) (cls col 1) (cls col 2)
    (cls_disjoint col (fin3_distinct 0).1)
    (cls_disjoint col (fin3_distinct 0).2.1)
    (cls_disjoint col (fin3_distinct 0).2.2)
    (cls_union col 0) (cls_indep hcol 0) (cls_indep hcol 1) (cls_indep hcol 2)
  have hpart (i : Fin 3) : edgeCountBetween G (cls col i) (cls col (i + 1)) =
      ∑ x ∈ cls col i, d1 G col x := by
    rw [edgeCountBetween_eq_sum_degIn_left]
    exact Finset.sum_congr rfl fun x hx => degIn_cls_eq_d1 G col hx
  have h01 : (0 : Fin 3) + 1 = 1 := rfl
  have h02 : (0 : Fin 3) + 2 = 2 := rfl
  have h12 : (1 : Fin 3) + 1 = 2 := rfl
  have h20 : (2 : Fin 3) + 1 = 0 := rfl
  have hd01 : Disjoint (cls col 0) (cls col 1) := by simpa [h01] using cls_disjoint col (fin3_distinct 0).1
  have hd02 : Disjoint (cls col 0) (cls col 2) := by simpa [h02] using cls_disjoint col (fin3_distinct 0).2.1
  have hd12 : Disjoint (cls col 1) (cls col 2) := by simpa [h01, h02] using cls_disjoint col (fin3_distinct 0).2.2
  have h0 : cls col 0 ∪ cls col 1 ∪ cls col 2 = univ := cls_union col 0
  rw [← h0, Finset.sum_union (Finset.disjoint_union_left.2 ⟨hd02, hd12⟩), Finset.sum_union hd01]
  have h0' := hpart 0; rw [h01] at h0'
  have h1' := hpart 1; rw [h12] at h1'
  have h2' := hpart 2; rw [h20] at h2'
  rw [hE, h0', h1', h2']

lemma sum_d2_eq_E_nat {V : Type} [Fintype V] (G : SimpleGraph V) (col : V → Fin 3)
    (hcol : ∀ x y, G.Adj x y → col x ≠ col y) :
    ∑ x : V, d2 G col x = G.edgeFinset.card := by
  have hE := edgeFinset_card_three_part G (cls col 0) (cls col 1) (cls col 2)
    (cls_disjoint col (fin3_distinct 0).1)
    (cls_disjoint col (fin3_distinct 0).2.1)
    (cls_disjoint col (fin3_distinct 0).2.2)
    (cls_union col 0) (cls_indep hcol 0) (cls_indep hcol 1) (cls_indep hcol 2)
  have hpart (i : Fin 3) : edgeCountBetween G (cls col i) (cls col (i + 1)) =
      ∑ y ∈ cls col (i + 1), d2 G col y := by
    rw [edgeCountBetween_eq_sum_degIn_right]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hstep : (i + 1) + 2 = i := (fin3_step i).2.2.1
    rw [← hstep]
    exact degIn_cls_eq_d2 G col hy
  have h01 : (0 : Fin 3) + 1 = 1 := rfl
  have h02 : (0 : Fin 3) + 2 = 2 := rfl
  have h12 : (1 : Fin 3) + 1 = 2 := rfl
  have h20 : (2 : Fin 3) + 1 = 0 := rfl
  have hd01 : Disjoint (cls col 0) (cls col 1) := by simpa [h01] using cls_disjoint col (fin3_distinct 0).1
  have hd02 : Disjoint (cls col 0) (cls col 2) := by simpa [h02] using cls_disjoint col (fin3_distinct 0).2.1
  have hd12 : Disjoint (cls col 1) (cls col 2) := by simpa [h01, h02] using cls_disjoint col (fin3_distinct 0).2.2
  have h0 : cls col 0 ∪ cls col 1 ∪ cls col 2 = univ := cls_union col 0
  rw [← h0, Finset.sum_union (Finset.disjoint_union_left.2 ⟨hd02, hd12⟩), Finset.sum_union hd01]
  have h0' := hpart 0; rw [h01] at h0'
  have h1' := hpart 1; rw [h12] at h1'
  have h2' := hpart 2; rw [h20] at h2'
  rw [hE, h0', h1', h2']
  omega

noncomputable def threeChoiceCut {V : Type} [Fintype V] (G : SimpleGraph V) (col : V → Fin 3)
    (c : Fin 3) : ℕ :=
  ∑ z ∈ cls col c, min (d1 G col z) (d2 G col z)

lemma three_choice_cut_bipartite_le {V : Type} [Fintype V] (G : SimpleGraph V)
    (col : V → Fin 3) (hcol : ∀ x y, G.Adj x y → col x ≠ col y) (c : Fin 3) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧
      (G.edgeFinset \ H.edgeFinset).card ≤ threeChoiceCut G col c := by
  set A := cls col (c + 1)
  set B := cls col (c + 2)
  set C := cls col c
  obtain ⟨hc01, hc02, hc12⟩ := fin3_distinct c
  have hAB : Disjoint A B := cls_disjoint col hc12
  have hAC : Disjoint A C := (cls_disjoint col hc01).symm
  have hBC : Disjoint B C := (cls_disjoint col hc02).symm
  have huniv : A ∪ B ∪ C = univ := by
    rw [← cls_union col c]
    ext x; simp only [Finset.mem_union]; tauto
  let S := A ∪ C.filter (fun z => degIn G A z ≤ degIn G B z)
  obtain ⟨H, hle, hbip, hdiff⟩ := cut_graph G S
  refine ⟨H, hle, hbip, ?_⟩
  rw [hdiff, greedy_cut_card_eq G A B C hAB hAC hBC huniv (cls_indep hcol c)]
  have hA0 : (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ A)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e he
    induction e using Sym2.ind with | _ u v =>
    rw [mem_edgeFinset, mem_edgeSet] at he
    intro hmem
    exact cls_indep hcol (c + 1) u (hmem u (Sym2.mem_mk_left u v)) v (hmem v (Sym2.mem_mk_right u v)) he
  have hB0 : (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ B)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e he
    induction e using Sym2.ind with | _ u v =>
    rw [mem_edgeFinset, mem_edgeSet] at he
    intro hmem
    exact cls_indep hcol (c + 2) u (hmem u (Sym2.mem_mk_left u v)) v (hmem v (Sym2.mem_mk_right u v)) he
  rw [hA0, hB0, zero_add, zero_add]
  refine le_of_eq ?_
  unfold threeChoiceCut
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [degIn_cls_eq_d1 G col hz, degIn_cls_eq_d2 G col hz]

lemma int_natAbs_of_nonpos {a : ℤ} (h : a ≤ 0) : (Int.natAbs a : ℤ) = -a := by
  rw [← Int.natAbs_neg, Int.natAbs_of_nonneg (by omega)]

lemma two_min_add_nat_abs_int (a b : ℕ) :
    2 * (min a b : ℤ) + (Int.natAbs ((a : ℤ) - b) : ℤ) = (a : ℤ) + b := by
  by_cases h : (a : ℤ) ≤ (b : ℤ)
  · rw [min_eq_left h, int_natAbs_of_nonpos (by omega)]
    omega
  · rw [min_eq_right (le_of_not_ge h), Int.natAbs_of_nonneg (by omega)]
    omega

lemma three_choice_sum_identity {V : Type} [Fintype V] (G : SimpleGraph V)
    (col : V → Fin 3) (hcol : ∀ x y, G.Adj x y → col x ≠ col y) :
    2 * (∑ c : Fin 3, (threeChoiceCut G col c : ℤ)) +
      ∑ x : V, (Int.natAbs ((d1 G col x : ℤ) - d2 G col x) : ℤ) =
    2 * (G.edgeFinset.card : ℤ) := by
  have h1 : 2 * ∑ c : Fin 3, (threeChoiceCut G col c : ℤ) =
      ∑ c : Fin 3, ∑ z ∈ cls col c, 2 * (min (d1 G col z) (d2 G col z) : ℤ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    unfold threeChoiceCut
    push_cast
    rw [Finset.mul_sum]
  rw [h1, sum_univ_eq_sum_fin3_cls_Z col (fun x => (Int.natAbs ((d1 G col x : ℤ) - d2 G col x) : ℤ)),
      ← Finset.sum_add_distrib]
  have hsum : ∀ c : Fin 3,
      (∑ z ∈ cls col c, 2 * (min (d1 G col z) (d2 G col z) : ℤ) +
        ∑ x ∈ cls col c, (Int.natAbs ((d1 G col x : ℤ) - d2 G col x) : ℤ)) =
      ∑ z ∈ cls col c, ((d1 G col z : ℤ) + d2 G col z) := by
    intro c
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => two_min_add_nat_abs_int (d1 G col z) (d2 G col z)
  rw [Finset.sum_congr rfl fun c _ => hsum c,
      ← sum_univ_eq_sum_fin3_cls_Z col (fun x => (d1 G col x : ℤ) + d2 G col x),
      Finset.sum_add_distrib]
  have hd1 : ∑ x : V, (d1 G col x : ℤ) = G.edgeFinset.card := by exact_mod_cast sum_d1_eq_E_nat G col hcol
  have hd2 : ∑ x : V, (d2 G col x : ℤ) = G.edgeFinset.card := by exact_mod_cast sum_d2_eq_E_nat G col hcol
  rw [hd1, hd2]
  ring

theorem three_choice_L1_bound {n : ℕ} {V : Type} [Fintype V] (G : SimpleGraph V)
    (col : V → Fin 3) (hcol : ∀ x y, G.Adj x y → col x ≠ col y)
    (hfail : ∀ H : SimpleGraph V, H ≤ G → H.IsBipartite → n ^ 2 < (G.edgeFinset \ H.edgeFinset).card) :
    3 * n ^ 2 + 3 ≤ G.edgeFinset.card ∧
      ∑ x : V, Int.natAbs ((d1 G col x : ℤ) - d2 G col x) ≤ 2 * (G.edgeFinset.card - 3 * n ^ 2 - 3) := by
  have hcut : ∀ c : Fin 3, n ^ 2 + 1 ≤ threeChoiceCut G col c := by
    intro c
    obtain ⟨H, hle, hbip, hle'⟩ := three_choice_cut_bipartite_le G col hcol c
    have hlt := hfail H hle hbip
    omega
  have hsum_cut : 3 * n ^ 2 + 3 ≤ ∑ c : Fin 3, threeChoiceCut G col c := by
    rw [sum_fin3]
    have h0 := hcut 0
    have h1 := hcut 1
    have h2 := hcut 2
    omega
  have hid := three_choice_sum_identity G col hcol
  have hsum_Z : 3 * (n : ℤ) ^ 2 + 3 ≤ ∑ c : Fin 3, (threeChoiceCut G col c : ℤ) := by
    exact_mod_cast hsum_cut
  have hl1_nonneg : 0 ≤ ∑ x : V, (Int.natAbs ((d1 G col x : ℤ) - d2 G col x) : ℤ) :=
    Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  have hE_ge : 3 * (n : ℤ) ^ 2 + 3 ≤ (G.edgeFinset.card : ℤ) := by linarith
  have hE_nat : 3 * n ^ 2 + 3 ≤ G.edgeFinset.card := by exact_mod_cast hE_ge
  refine ⟨hE_nat, ?_⟩
  have hl1_Z : (∑ x : V, (Int.natAbs ((d1 G col x : ℤ) - d2 G col x) : ℤ)) ≤
      2 * ((G.edgeFinset.card : ℤ) - 3 * (n : ℤ) ^ 2 - 3) := by
    linarith
  have hsub : G.edgeFinset.card - 3 * n ^ 2 - 3 = G.edgeFinset.card - (3 * n ^ 2 + 3) := by omega
  have hE_diff : ((G.edgeFinset.card - 3 * n ^ 2 - 3 : ℕ) : ℤ) =
      (G.edgeFinset.card : ℤ) - 3 * (n : ℤ) ^ 2 - 3 := by
    rw [hsub, Nat.cast_sub hE_nat]
    push_cast
    ring
  have hl1_cast : ((∑ x : V, Int.natAbs ((d1 G col x : ℤ) - d2 G col x) : ℕ) : ℤ) =
      ∑ x : V, (Int.natAbs ((d1 G col x : ℤ) - d2 G col x) : ℤ) := Nat.cast_sum _ _
  exact Int.ofNat_le.1 (by rw [hl1_cast, Nat.cast_mul, Nat.cast_ofNat, hE_diff]; exact hl1_Z)

noncomputable def onePass3ChoiceCost {V : Type} [Fintype V] (G : SimpleGraph V) (col : V → Fin 3)
    (c a b : Fin 3) : ℕ :=
  let A := cls col a
  let B := cls col b
  let C := cls col c
  let CA := C.filter (fun z => degIn G A z ≤ degIn G B z)
  let CB := C \ CA
  let T := B.filter (fun x => degIn G A x + degIn G CA x < degIn G CB x)
  edgeCountBetween G A T +
    ∑ z ∈ C, min (degIn G (A ∪ T) z) (degIn G (B \ T) z)

/-- Cut cost after moving an arbitrary subset of one class and optimally placing
the vertices of the remaining class while keeping class `a` together. -/
noncomputable def fixedClassCutCost {V : Type} [Fintype V] (G : SimpleGraph V)
    (col : V → Fin 3) (c a b : Fin 3) (T : Finset V) : ℕ :=
  edgeCountBetween G (cls col a) T +
    ∑ z ∈ cls col c, min (degIn G (cls col a ∪ T) z) (degIn G (cls col b \ T) z)

theorem fixed_class_cut_bipartite_le {V : Type} [Fintype V] (G : SimpleGraph V)
    (col : V → Fin 3) (hcol : ∀ x y, G.Adj x y → col x ≠ col y)
    (c : Fin 3) (a b : Fin 3) (hca : c ≠ a) (hcb : c ≠ b) (hab : a ≠ b)
    (T : Finset V) (hT : T ⊆ cls col b)
    (hall : cls col a ∪ cls col b ∪ cls col c = univ) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧
      (G.edgeFinset \ H.edgeFinset).card ≤ fixedClassCutCost G col c a b T := by
  set A := cls col a
  set B := cls col b
  set C := cls col c
  set S0 := A ∪ T
  set S1 := B \ T
  have hAB : Disjoint A B := cls_disjoint col hab
  have hAC : Disjoint A C := cls_disjoint col hca.symm
  have hBC : Disjoint B C := cls_disjoint col hcb.symm
  have hTB : T ⊆ B := hT
  have hAT : Disjoint A T := Finset.disjoint_of_subset_right hTB hAB
  have hS01 : Disjoint S0 S1 := Finset.disjoint_union_left.2
    ⟨Finset.disjoint_of_subset_right Finset.sdiff_subset hAB, disjoint_sdiff_self_right⟩
  have hS0C : Disjoint S0 C := Finset.disjoint_union_left.2
    ⟨hAC, Finset.disjoint_of_subset_left hTB hBC⟩
  have hS1C : Disjoint S1 C := Finset.disjoint_of_subset_left Finset.sdiff_subset hBC
  have huniv' : S0 ∪ S1 ∪ C = univ := by
    rw [← hall]
    ext x
    simp only [S0, S1, Finset.mem_union, Finset.mem_sdiff]
    by_cases hxT : x ∈ T
    · have hxB : x ∈ B := hTB hxT; tauto
    · tauto
  let S := S0 ∪ C.filter (fun z => degIn G S0 z ≤ degIn G S1 z)
  obtain ⟨H, hle, hbip, hdiff⟩ := cut_graph G S
  refine ⟨H, hle, hbip, ?_⟩
  rw [hdiff, greedy_cut_card_eq G S0 S1 C hS01 hS0C hS1C huniv' (cls_indep hcol c)]
  have hE0 : (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ S0)).card = edgeCountBetween G A T := by
    rw [← edgeCountBetween_eq_filter_union G A T hAT (cls_indep hcol a)
      (fun x hx y hy => cls_indep hcol b x (hTB hx) y (hTB hy))]
  have hE1 : (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ S1)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e he
    induction e using Sym2.ind with | _ u v =>
    rw [mem_edgeFinset, mem_edgeSet] at he
    intro hmem
    exact cls_indep hcol b u (Finset.sdiff_subset (hmem u (Sym2.mem_mk_left u v)))
      v (Finset.sdiff_subset (hmem v (Sym2.mem_mk_right u v))) he
  rw [hE0, hE1, add_zero]
  exact le_rfl

theorem one_pass_3choice_bipartite_le {V : Type} [Fintype V] (G : SimpleGraph V)
    (col : V → Fin 3) (hcol : ∀ x y, G.Adj x y → col x ≠ col y)
    (c : Fin 3) (a b : Fin 3) (hca : c ≠ a) (hcb : c ≠ b) (hab : a ≠ b)
    (hall : cls col a ∪ cls col b ∪ cls col c = univ) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧
      (G.edgeFinset \ H.edgeFinset).card ≤ onePass3ChoiceCost G col c a b := by
  let A := cls col a
  let B := cls col b
  let C := cls col c
  let CA := C.filter (fun z => degIn G A z ≤ degIn G B z)
  let CB := C \ CA
  let T := B.filter (fun x => degIn G A x + degIn G CA x < degIn G CB x)
  exact fixed_class_cut_bipartite_le G col hcol c a b hca hcb hab T
    (Finset.filter_subset _ _) hall

lemma one_pass_3choice_le_cut {V : Type} [Fintype V] (G : SimpleGraph V) (col : V → Fin 3)
    (c a b : Fin 3) (hca : c ≠ a) (hcb : c ≠ b) (hab : a ≠ b) :
    let A := cls col a
    let B := cls col b
    let C := cls col c
    let CA := C.filter (fun z => degIn G A z ≤ degIn G B z)
    let CB := C \ CA
    let T := B.filter (fun x => degIn G A x + degIn G CA x < degIn G CB x)
    onePass3ChoiceCost G col c a b +
      ∑ x ∈ T, (degIn G CB x - (degIn G A x + degIn G CA x)) ≤
      ∑ z ∈ C, min (degIn G A z) (degIn G B z) := by
  intro A B C CA CB T
  have hAB : Disjoint A B := cls_disjoint col hab
  have hAC : Disjoint A C := cls_disjoint col hca.symm
  have hBC : Disjoint B C := cls_disjoint col hcb.symm
  have hTB : T ⊆ B := Finset.filter_subset _ _
  have hAT : Disjoint A T := Finset.disjoint_of_subset_right hTB hAB
  have hCA_sub : CA ⊆ C := Finset.filter_subset _ _
  have hCB_sub : CB ⊆ C := Finset.sdiff_subset
  have hCACB : Disjoint CA CB := disjoint_sdiff_self_right
  have hunC : CA ∪ CB = C := Finset.union_sdiff_of_subset hCA_sub
  have hsplit_C : ∑ z ∈ C, min (degIn G (A ∪ T) z) (degIn G (B \ T) z) ≤
      ∑ z ∈ CA, degIn G (A ∪ T) z + ∑ z ∈ CB, degIn G (B \ T) z := by
    rw [← hunC, Finset.sum_union hCACB]
    exact Nat.add_le_add
      (Finset.sum_le_sum fun z _ => min_le_left _ _)
      (Finset.sum_le_sum fun z _ => min_le_right _ _)
  have hCA_eq : ∑ z ∈ CA, degIn G (A ∪ T) z = ∑ z ∈ CA, degIn G A z + ∑ x ∈ T, degIn G CA x := by
    have hpt : ∀ z ∈ CA, degIn G (A ∪ T) z = degIn G A z + degIn G T z :=
      fun z _ => degIn_union G A T hAT z
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
    congr 1
    rw [← edgeCountBetween_eq_sum_degIn_left, edgeCountBetween_eq_sum_degIn_right]
  have hCB_eq : ∑ z ∈ CB, degIn G (B \ T) z + ∑ x ∈ T, degIn G CB x = ∑ z ∈ CB, degIn G B z := by
    have hpt : ∀ z ∈ CB, degIn G (B \ T) z + degIn G T z = degIn G B z :=
      fun z _ => degIn_sdiff G B T hTB z
    rw [← edgeCountBetween_eq_sum_degIn_right G CB T, edgeCountBetween_eq_sum_degIn_left,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hpt
  have hAT_eq : edgeCountBetween G A T = ∑ x ∈ T, degIn G A x :=
    edgeCountBetween_eq_sum_degIn_right G A T
  have hthree : ∑ z ∈ CA, degIn G A z + ∑ z ∈ CB, degIn G B z =
      ∑ z ∈ C, min (degIn G A z) (degIn G B z) := by
    have h0 : ∑ z ∈ CA, degIn G A z = ∑ z ∈ CA, min (degIn G A z) (degIn G B z) :=
      Finset.sum_congr rfl fun z hz => (min_eq_left (Finset.mem_filter.1 hz).2).symm
    have h1 : ∑ z ∈ CB, degIn G B z = ∑ z ∈ CB, min (degIn G A z) (degIn G B z) := by
      refine Finset.sum_congr rfl fun z hz => ?_
      have hnot : ¬ (degIn G A z ≤ degIn G B z) := fun h =>
        (Finset.mem_sdiff.1 hz).2 (Finset.mem_filter.2 ⟨hCB_sub hz, h⟩)
      exact (min_eq_right (le_of_lt (lt_of_not_ge hnot))).symm
    rw [h0, h1, ← Finset.sum_union hCACB, hunC]
  have hT_sub : ∑ x ∈ T, (degIn G CB x - (degIn G A x + degIn G CA x)) +
      (∑ x ∈ T, degIn G A x + ∑ x ∈ T, degIn G CA x) = ∑ x ∈ T, degIn G CB x := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hlt := (Finset.mem_filter.1 hx).2
    omega
  dsimp only [onePass3ChoiceCost]
  change edgeCountBetween G A T + ∑ z ∈ C, min (degIn G (A ∪ T) z) (degIn G (B \ T) z) +
      ∑ x ∈ T, (degIn G CB x - (degIn G A x + degIn G CA x)) ≤
      ∑ z ∈ C, min (degIn G A z) (degIn G B z)
  omega

/-! ## Section 3: OptHalfNS cut family, exact global identity, and Jensen sharpening -/

noncomputable def Bplus {V : Type} [Fintype V] (G : SimpleGraph V) (col : V → Fin 3)
    (c : Fin 3) : Finset V :=
  (cls col (c + 2)).filter (fun b => d2 G col b < d1 G col b)

noncomputable def Aplus {V : Type} [Fintype V] (G : SimpleGraph V) (col : V → Fin 3)
    (c : Fin 3) : Finset V :=
  (cls col (c + 1)).filter (fun a => d1 G col a < d2 G col a)

noncomputable def optHalfNS_A {V : Type} [Fintype V] (G : SimpleGraph V) (col : V → Fin 3)
    (c : Fin 3) (v : V) : ℕ :=
  let A := cls col (c + 1)
  let B := cls col (c + 2)
  let C := cls col c
  let T := (Bplus G col c).filter (G.Adj v)
  edgeCountBetween G A T + ∑ z ∈ C, min (degIn G (A ∪ T) z) (degIn G (B \ T) z)

noncomputable def optHalfNS_B {V : Type} [Fintype V] (G : SimpleGraph V) (col : V → Fin 3)
    (c : Fin 3) (v : V) : ℕ :=
  let A := cls col (c + 1)
  let B := cls col (c + 2)
  let C := cls col c
  let T := (Aplus G col c).filter (G.Adj v)
  edgeCountBetween G B T + ∑ z ∈ C, min (degIn G (B ∪ T) z) (degIn G (A \ T) z)

theorem optHalfNS_A_bipartite_le {V : Type} [Fintype V] (G : SimpleGraph V)
    (col : V → Fin 3) (hcol : ∀ x y, G.Adj x y → col x ≠ col y)
    (c : Fin 3) (v : V) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧
      (G.edgeFinset \ H.edgeFinset).card ≤ optHalfNS_A G col c v := by
  set A := cls col (c + 1)
  set B := cls col (c + 2)
  set C := cls col c
  set T := (Bplus G col c).filter (G.Adj v)
  obtain ⟨hc01, hc02, hc12⟩ := fin3_distinct c
  have hAB : Disjoint A B := cls_disjoint col hc12
  have hAC : Disjoint A C := (cls_disjoint col hc01).symm
  have hBC : Disjoint B C := (cls_disjoint col hc02).symm
  have hTB : T ⊆ B := Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hAT : Disjoint A T := Finset.disjoint_of_subset_right hTB hAB
  have hS01 : Disjoint (A ∪ T) (B \ T) := Finset.disjoint_union_left.2
    ⟨Finset.disjoint_of_subset_right Finset.sdiff_subset hAB, disjoint_sdiff_self_right⟩
  have hS0C : Disjoint (A ∪ T) C := Finset.disjoint_union_left.2
    ⟨hAC, Finset.disjoint_of_subset_left hTB hBC⟩
  have hS1C : Disjoint (B \ T) C := Finset.disjoint_of_subset_left Finset.sdiff_subset hBC
  have huniv : (A ∪ T) ∪ (B \ T) ∪ C = univ := by
    rw [← cls_union col c]
    ext x; simp only [Finset.mem_union, Finset.mem_sdiff]
    by_cases hxT : x ∈ T
    · have hxB : x ∈ B := hTB hxT; tauto
    · tauto
  let S := (A ∪ T) ∪ C.filter (fun z => degIn G (A ∪ T) z ≤ degIn G (B \ T) z)
  obtain ⟨H, hle, hbip, hdiff⟩ := cut_graph G S
  refine ⟨H, hle, hbip, ?_⟩
  rw [hdiff, greedy_cut_card_eq G (A ∪ T) (B \ T) C hS01 hS0C hS1C huniv (cls_indep hcol c)]
  have hE0 : (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ A ∪ T)).card = edgeCountBetween G A T := by
    rw [← edgeCountBetween_eq_filter_union G A T hAT (cls_indep hcol (c + 1))
      (fun x hx y hy => cls_indep hcol (c + 2) x (hTB hx) y (hTB hy))]
  have hE1 : (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ B \ T)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e he
    induction e using Sym2.ind with | _ u v =>
    rw [mem_edgeFinset, mem_edgeSet] at he
    intro hmem
    exact cls_indep hcol (c + 2) u (Finset.sdiff_subset (hmem u (Sym2.mem_mk_left u v)))
      v (Finset.sdiff_subset (hmem v (Sym2.mem_mk_right u v))) he
  rw [hE0, hE1, add_zero]
  exact le_rfl

theorem optHalfNS_B_bipartite_le {V : Type} [Fintype V] (G : SimpleGraph V)
    (col : V → Fin 3) (hcol : ∀ x y, G.Adj x y → col x ≠ col y)
    (c : Fin 3) (v : V) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧
      (G.edgeFinset \ H.edgeFinset).card ≤ optHalfNS_B G col c v := by
  set A := cls col (c + 1)
  set B := cls col (c + 2)
  set C := cls col c
  set T := (Aplus G col c).filter (G.Adj v)
  obtain ⟨hc01, hc02, hc12⟩ := fin3_distinct c
  have hBA : Disjoint B A := cls_disjoint col hc12.symm
  have hBC : Disjoint B C := (cls_disjoint col hc02).symm
  have hAC : Disjoint A C := (cls_disjoint col hc01).symm
  have hTA : T ⊆ A := Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hBT : Disjoint B T := Finset.disjoint_of_subset_right hTA hBA
  have hS01 : Disjoint (B ∪ T) (A \ T) := Finset.disjoint_union_left.2
    ⟨Finset.disjoint_of_subset_right Finset.sdiff_subset hBA, disjoint_sdiff_self_right⟩
  have hS0C : Disjoint (B ∪ T) C := Finset.disjoint_union_left.2
    ⟨hBC, Finset.disjoint_of_subset_left hTA hAC⟩
  have hS1C : Disjoint (A \ T) C := Finset.disjoint_of_subset_left Finset.sdiff_subset hAC
  have huniv : (B ∪ T) ∪ (A \ T) ∪ C = univ := by
    rw [← cls_union col c]
    ext x; simp only [Finset.mem_union, Finset.mem_sdiff]
    by_cases hxT : x ∈ T
    · have hxA : x ∈ A := hTA hxT; tauto
    · tauto
  let S := (B ∪ T) ∪ C.filter (fun z => degIn G (B ∪ T) z ≤ degIn G (A \ T) z)
  obtain ⟨H, hle, hbip, hdiff⟩ := cut_graph G S
  refine ⟨H, hle, hbip, ?_⟩
  rw [hdiff, greedy_cut_card_eq G (B ∪ T) (A \ T) C hS01 hS0C hS1C huniv (cls_indep hcol c)]
  have hE0 : (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ B ∪ T)).card = edgeCountBetween G B T := by
    rw [← edgeCountBetween_eq_filter_union G B T hBT (cls_indep hcol (c + 2))
      (fun x hx y hy => cls_indep hcol (c + 1) x (hTA hx) y (hTA hy))]
  have hE1 : (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ A \ T)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e he
    induction e using Sym2.ind with | _ u v =>
    rw [mem_edgeFinset, mem_edgeSet] at he
    intro hmem
    exact cls_indep hcol (c + 1) u (Finset.sdiff_subset (hmem u (Sym2.mem_mk_left u v)))
      v (Finset.sdiff_subset (hmem v (Sym2.mem_mk_right u v))) he
  rw [hE0, hE1, add_zero]
  exact le_rfl

lemma two_min_shift_int (a b k : ℤ) :
    2 * min (a + k) (b - k) = 2 * b - 2 * k - 2 * max 0 (b - a - 2 * k) := by
  by_cases h : a + k ≤ b - k
  · rw [min_eq_left h, max_eq_right (by omega)]
    omega
  · rw [min_eq_right (le_of_not_ge h), max_eq_left (by omega)]
    omega

lemma sq_plus_abs_mul_eq_int (a b : ℤ) :
    (a - b) ^ 2 + (a + b) * (Int.natAbs (a - b) : ℤ) = 2 * max a b * (Int.natAbs (a - b) : ℤ) := by
  by_cases h : a ≤ b
  · rw [max_eq_right h, int_natAbs_of_nonpos (by omega)]
    ring
  · rw [max_eq_left (le_of_not_ge h), Int.natAbs_of_nonneg (by omega)]
    ring

noncomputable def optHalfNS_phi {V : Type} [Fintype V] (G : SimpleGraph V) (col : V → Fin 3) : ℤ :=
  ∑ c : Fin 3, ∑ v ∈ cls col c, ∑ z ∈ cls col c,
    (max 0 ((d2 G col z : ℤ) - (d1 G col z : ℤ) -
        2 * (degIn G ((Bplus G col c).filter (G.Adj v)) z : ℤ)) +
     max 0 ((d1 G col z : ℤ) - (d2 G col z : ℤ) -
        2 * (degIn G ((Aplus G col c).filter (G.Adj v)) z : ℤ)))

noncomputable def optHalfNS_phi_jensen {V : Type} [Fintype V] (G : SimpleGraph V)
    (col : V → Fin 3) (m : ℕ) : ℤ :=
  ∑ c : Fin 3, ∑ z ∈ cls col c,
    (max 0 ((m : ℤ) * ((d2 G col z : ℤ) - (d1 G col z : ℤ)) -
        2 * ∑ x ∈ (Bplus G col c).filter (G.Adj z), (d1 G col x : ℤ)) +
     max 0 ((m : ℤ) * ((d1 G col z : ℤ) - (d2 G col z : ℤ)) -
        2 * ∑ x ∈ (Aplus G col c).filter (G.Adj z), (d2 G col x : ℤ)))

lemma sum_filter_adj_swap {V : Type} [Fintype V] (G : SimpleGraph V) (S T : Finset V)
    (f : V → ℤ) :
    ∑ v ∈ S, ∑ x ∈ T.filter (G.Adj v), f x = ∑ x ∈ T, (degIn G S x : ℤ) * f x := by
  calc
    ∑ v ∈ S, ∑ x ∈ T.filter (G.Adj v), f x
        = ∑ v ∈ S, ∑ x ∈ T, if G.Adj v x then f x else 0 :=
          Finset.sum_congr rfl fun v _ => Finset.sum_filter _ _
    _ = ∑ x ∈ T, ∑ v ∈ S, if G.Adj v x then f x else 0 := Finset.sum_comm
    _ = ∑ x ∈ T, ∑ v ∈ S, if G.Adj x v then f x else 0 := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun v _ => ?_
          simp only [G.adj_comm]
    _ = ∑ x ∈ T, ∑ _v ∈ S.filter (G.Adj x), f x :=
          Finset.sum_congr rfl fun x _ => (Finset.sum_filter _ _).symm
    _ = ∑ x ∈ T, (degIn G S x : ℤ) * f x := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_const, nsmul_eq_mul, degIn]

lemma sum_cls_degIn_Bplus_filter_eq {V : Type} [Fintype V] (G : SimpleGraph V)
    (col : V → Fin 3) (c : Fin 3) (v : V) :
    ∑ z ∈ cls col c, (degIn G ((Bplus G col c).filter (G.Adj v)) z : ℤ) =
      ∑ b ∈ (Bplus G col c).filter (G.Adj v), (d1 G col b : ℤ) := by
  have hc := edgeCountBetween_eq_sum_degIn_left G (cls col c) ((Bplus G col c).filter (G.Adj v))
  have hr := edgeCountBetween_eq_sum_degIn_right G (cls col c) ((Bplus G col c).filter (G.Adj v))
  have hZ : ∑ z ∈ cls col c, (degIn G ((Bplus G col c).filter (G.Adj v)) z : ℤ) =
      ∑ b ∈ (Bplus G col c).filter (G.Adj v), (degIn G (cls col c) b : ℤ) := by
    exact_mod_cast hc.symm.trans hr
  rw [hZ]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hbB : b ∈ cls col (c + 2) := (Finset.mem_filter.1 (Finset.mem_filter.1 hb).1).1
  rw [← (fin3_step c).2.1]
  exact_mod_cast degIn_cls_eq_d1 G col hbB

lemma edgeCountBetween_A_Bplus_filter_eq {V : Type} [Fintype V] (G : SimpleGraph V)
    (col : V → Fin 3) (c : Fin 3) (v : V) :
    (edgeCountBetween G (cls col (c + 1)) ((Bplus G col c).filter (G.Adj v)) : ℤ) =
      ∑ b ∈ (Bplus G col c).filter (G.Adj v), (d2 G col b : ℤ) := by
  have hZ : (edgeCountBetween G (cls col (c + 1)) ((Bplus G col c).filter (G.Adj v)) : ℤ) =
      ∑ b ∈ (Bplus G col c).filter (G.Adj v), (degIn G (cls col (c + 1)) b : ℤ) := by
    exact_mod_cast edgeCountBetween_eq_sum_degIn_right G (cls col (c + 1)) ((Bplus G col c).filter (G.Adj v))
  rw [hZ]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hbB : b ∈ cls col (c + 2) := (Finset.mem_filter.1 (Finset.mem_filter.1 hb).1).1
  rw [← (fin3_step c).2.2.2]
  exact_mod_cast degIn_cls_eq_d2 G col hbB

lemma sum_cls_degIn_Aplus_filter_eq {V : Type} [Fintype V] (G : SimpleGraph V)
    (col : V → Fin 3) (c : Fin 3) (v : V) :
    ∑ z ∈ cls col c, (degIn G ((Aplus G col c).filter (G.Adj v)) z : ℤ) =
      ∑ a ∈ (Aplus G col c).filter (G.Adj v), (d2 G col a : ℤ) := by
  have hc := edgeCountBetween_eq_sum_degIn_left G (cls col c) ((Aplus G col c).filter (G.Adj v))
  have hr := edgeCountBetween_eq_sum_degIn_right G (cls col c) ((Aplus G col c).filter (G.Adj v))
  have hZ : ∑ z ∈ cls col c, (degIn G ((Aplus G col c).filter (G.Adj v)) z : ℤ) =
      ∑ a ∈ (Aplus G col c).filter (G.Adj v), (degIn G (cls col c) a : ℤ) := by
    exact_mod_cast hc.symm.trans hr
  rw [hZ]
  refine Finset.sum_congr rfl fun a ha => ?_
  have haA : a ∈ cls col (c + 1) := (Finset.mem_filter.1 (Finset.mem_filter.1 ha).1).1
  rw [← (fin3_step c).2.2.1]
  exact_mod_cast degIn_cls_eq_d2 G col haA

lemma edgeCountBetween_B_Aplus_filter_eq {V : Type} [Fintype V] (G : SimpleGraph V)
    (col : V → Fin 3) (c : Fin 3) (v : V) :
    (edgeCountBetween G (cls col (c + 2)) ((Aplus G col c).filter (G.Adj v)) : ℤ) =
      ∑ a ∈ (Aplus G col c).filter (G.Adj v), (d1 G col a : ℤ) := by
  have hZ : (edgeCountBetween G (cls col (c + 2)) ((Aplus G col c).filter (G.Adj v)) : ℤ) =
      ∑ a ∈ (Aplus G col c).filter (G.Adj v), (degIn G (cls col (c + 2)) a : ℤ) := by
    exact_mod_cast edgeCountBetween_eq_sum_degIn_right G (cls col (c + 2)) ((Aplus G col c).filter (G.Adj v))
  rw [hZ]
  refine Finset.sum_congr rfl fun a ha => ?_
  have haA : a ∈ cls col (c + 1) := (Finset.mem_filter.1 (Finset.mem_filter.1 ha).1).1
  rw [← (fin3_step c).1]
  exact_mod_cast degIn_cls_eq_d1 G col haA

lemma degIn_le_of_subset {V : Type} [Fintype V] (G : SimpleGraph V) {S T : Finset V}
    (hTS : T ⊆ S) (z : V) : degIn G T z ≤ degIn G S z :=
  Finset.card_le_card (Finset.filter_subset_filter _ hTS)

lemma two_mul_optHalfNS_A_eq {V : Type} [Fintype V] (G : SimpleGraph V) (col : V → Fin 3)
    (c : Fin 3) (v : V) :
    2 * (optHalfNS_A G col c v : ℤ) =
      2 * (edgeCountBetween G (cls col (c + 2)) (cls col c) : ℤ) -
        2 * ∑ b ∈ (Bplus G col c).filter (G.Adj v), ((d1 G col b : ℤ) - (d2 G col b : ℤ)) -
        2 * ∑ z ∈ cls col c, max 0 ((d2 G col z : ℤ) - (d1 G col z : ℤ) -
          2 * (degIn G ((Bplus G col c).filter (G.Adj v)) z : ℤ)) := by
  let A := cls col (c + 1)
  let B := cls col (c + 2)
  let C := cls col c
  let T := (Bplus G col c).filter (G.Adj v)
  have hAB : Disjoint A B := cls_disjoint col (fin3_distinct c).2.2
  have hTB : T ⊆ B := Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hAT : Disjoint A T := Finset.disjoint_of_subset_right hTB hAB
  have hmin : ∀ z ∈ cls col c,
      2 * min (degIn G (cls col (c + 1) ∪ (Bplus G col c).filter (G.Adj v)) z : ℤ)
          (degIn G (cls col (c + 2) \ (Bplus G col c).filter (G.Adj v)) z : ℤ) =
        2 * (d2 G col z : ℤ) - 2 * (degIn G ((Bplus G col c).filter (G.Adj v)) z : ℤ) -
          2 * max 0 ((d2 G col z : ℤ) - (d1 G col z : ℤ) -
            2 * (degIn G ((Bplus G col c).filter (G.Adj v)) z : ℤ)) := by
    intro z hz
    have h1 : (degIn G (cls col (c + 1) ∪ (Bplus G col c).filter (G.Adj v)) z : ℤ) =
        (d1 G col z : ℤ) + (degIn G ((Bplus G col c).filter (G.Adj v)) z : ℤ) := by
      change (degIn G (A ∪ T) z : ℤ) = (d1 G col z : ℤ) + (degIn G T z : ℤ)
      rw [degIn_union G A T hAT z, degIn_cls_eq_d1 G col hz]
      push_cast; rfl
    have h2 : (degIn G (cls col (c + 2) \ (Bplus G col c).filter (G.Adj v)) z : ℤ) =
        (d2 G col z : ℤ) - (degIn G ((Bplus G col c).filter (G.Adj v)) z : ℤ) := by
      change (degIn G (B \ T) z : ℤ) = (d2 G col z : ℤ) - (degIn G T z : ℤ)
      have hsd := degIn_sdiff G B T hTB z
      rw [degIn_cls_eq_d2 G col hz] at hsd
      omega
    rw [h1, h2]
    exact two_min_shift_int (d1 G col z) (d2 G col z) (degIn G T z)
  have hsum_d2 : ∑ z ∈ C, (d2 G col z : ℤ) = (edgeCountBetween G B C : ℤ) := by
    have hr := edgeCountBetween_eq_sum_degIn_right G B C
    have hz : ∑ z ∈ C, (d2 G col z : ℤ) = ∑ z ∈ C, (degIn G B z : ℤ) :=
      Finset.sum_congr rfl fun z hz => by rw [degIn_cls_eq_d2 G col hz]
    rw [hz]
    exact_mod_cast hr.symm
  unfold optHalfNS_A
  dsimp only
  push_cast
  rw [mul_add, Finset.mul_sum, Finset.sum_congr rfl hmin]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [edgeCountBetween_A_Bplus_filter_eq G col c v, sum_cls_degIn_Bplus_filter_eq G col c v, hsum_d2]
  dsimp only [B, C]
  ring

lemma two_mul_optHalfNS_B_eq {V : Type} [Fintype V] (G : SimpleGraph V) (col : V → Fin 3)
    (c : Fin 3) (v : V) :
    2 * (optHalfNS_B G col c v : ℤ) =
      2 * (edgeCountBetween G (cls col (c + 1)) (cls col c) : ℤ) -
        2 * ∑ a ∈ (Aplus G col c).filter (G.Adj v), ((d2 G col a : ℤ) - (d1 G col a : ℤ)) -
        2 * ∑ z ∈ cls col c, max 0 ((d1 G col z : ℤ) - (d2 G col z : ℤ) -
          2 * (degIn G ((Aplus G col c).filter (G.Adj v)) z : ℤ)) := by
  let A := cls col (c + 1)
  let B := cls col (c + 2)
  let C := cls col c
  let T := (Aplus G col c).filter (G.Adj v)
  have hBA : Disjoint B A := cls_disjoint col (fin3_distinct c).2.2.symm
  have hTA : T ⊆ A := Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hBT : Disjoint B T := Finset.disjoint_of_subset_right hTA hBA
  have hmin : ∀ z ∈ cls col c,
      2 * min (degIn G (cls col (c + 2) ∪ (Aplus G col c).filter (G.Adj v)) z : ℤ)
          (degIn G (cls col (c + 1) \ (Aplus G col c).filter (G.Adj v)) z : ℤ) =
        2 * (d1 G col z : ℤ) - 2 * (degIn G ((Aplus G col c).filter (G.Adj v)) z : ℤ) -
          2 * max 0 ((d1 G col z : ℤ) - (d2 G col z : ℤ) -
            2 * (degIn G ((Aplus G col c).filter (G.Adj v)) z : ℤ)) := by
    intro z hz
    have h1 : (degIn G (cls col (c + 2) ∪ (Aplus G col c).filter (G.Adj v)) z : ℤ) =
        (d2 G col z : ℤ) + (degIn G ((Aplus G col c).filter (G.Adj v)) z : ℤ) := by
      change (degIn G (B ∪ T) z : ℤ) = (d2 G col z : ℤ) + (degIn G T z : ℤ)
      rw [degIn_union G B T hBT z, degIn_cls_eq_d2 G col hz]
      push_cast; rfl
    have h2 : (degIn G (cls col (c + 1) \ (Aplus G col c).filter (G.Adj v)) z : ℤ) =
        (d1 G col z : ℤ) - (degIn G ((Aplus G col c).filter (G.Adj v)) z : ℤ) := by
      change (degIn G (A \ T) z : ℤ) = (d1 G col z : ℤ) - (degIn G T z : ℤ)
      have hsd := degIn_sdiff G A T hTA z
      rw [degIn_cls_eq_d1 G col hz] at hsd
      omega
    rw [h1, h2]
    exact two_min_shift_int (d2 G col z) (d1 G col z) (degIn G T z)
  have hsum_d1 : ∑ z ∈ C, (d1 G col z : ℤ) = (edgeCountBetween G A C : ℤ) := by
    have hr := edgeCountBetween_eq_sum_degIn_right G A C
    have hz : ∑ z ∈ C, (d1 G col z : ℤ) = ∑ z ∈ C, (degIn G A z : ℤ) :=
      Finset.sum_congr rfl fun z hz => by rw [degIn_cls_eq_d1 G col hz]
    rw [hz]
    exact_mod_cast hr.symm
  unfold optHalfNS_B
  dsimp only
  push_cast
  rw [mul_add, Finset.mul_sum, Finset.sum_congr rfl hmin]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [edgeCountBetween_B_Aplus_filter_eq G col c v, sum_cls_degIn_Aplus_filter_eq G col c v, hsum_d1]
  dsimp only [A, C]
  ring

lemma sum_Bplus_diff_eq {V : Type} [Fintype V] (G : SimpleGraph V) (col : V → Fin 3) (c : Fin 3) :
    ∑ v ∈ cls col c, ∑ b ∈ (Bplus G col c).filter (G.Adj v), ((d1 G col b : ℤ) - (d2 G col b : ℤ)) =
      ∑ b ∈ Bplus G col c, (d1 G col b : ℤ) * ((d1 G col b : ℤ) - (d2 G col b : ℤ)) := by
  rw [sum_filter_adj_swap G (cls col c) (Bplus G col c)]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hbB : b ∈ cls col (c + 2) := (Finset.mem_filter.1 hb).1
  rw [← (fin3_step c).2.1]
  rw [degIn_cls_eq_d1 G col hbB]

lemma sum_Aplus_diff_eq {V : Type} [Fintype V] (G : SimpleGraph V) (col : V → Fin 3) (c : Fin 3) :
    ∑ v ∈ cls col c, ∑ a ∈ (Aplus G col c).filter (G.Adj v), ((d2 G col a : ℤ) - (d1 G col a : ℤ)) =
      ∑ a ∈ Aplus G col c, (d2 G col a : ℤ) * ((d2 G col a : ℤ) - (d1 G col a : ℤ)) := by
  rw [sum_filter_adj_swap G (cls col c) (Aplus G col c)]
  refine Finset.sum_congr rfl fun a ha => ?_
  have haA : a ∈ cls col (c + 1) := (Finset.mem_filter.1 ha).1
  rw [← (fin3_step c).2.2.1]
  rw [degIn_cls_eq_d2 G col haA]

lemma sum_Bplus_Aplus_class_eq {V : Type} [Fintype V] (G : SimpleGraph V) (col : V → Fin 3)
    (i : Fin 3) :
    2 * ∑ b ∈ Bplus G col (i + 1), (d1 G col b : ℤ) * ((d1 G col b : ℤ) - (d2 G col b : ℤ)) +
      2 * ∑ a ∈ Aplus G col (i + 2), (d2 G col a : ℤ) * ((d2 G col a : ℤ) - (d1 G col a : ℤ)) =
      ∑ x ∈ cls col i, (((d1 G col x : ℤ) - (d2 G col x : ℤ)) ^ 2 +
        ((d1 G col x : ℤ) + (d2 G col x : ℤ)) *
          (Int.natAbs ((d1 G col x : ℤ) - (d2 G col x : ℤ)) : ℤ)) := by
  let Bp := Bplus G col (i + 1)
  let Ap := Aplus G col (i + 2)
  have hBsub : Bp = (cls col i).filter (fun x => d2 G col x < d1 G col x) := by
    dsimp only [Bp, Bplus]
    rw [(fin3_step i).2.2.1]
  have hAsub : Ap = (cls col i).filter (fun x => d1 G col x < d2 G col x) := by
    dsimp only [Ap, Aplus]
    rw [(fin3_step i).2.1]
  change 2 * ∑ b ∈ Bp, (d1 G col b : ℤ) * ((d1 G col b : ℤ) - (d2 G col b : ℤ)) +
      2 * ∑ a ∈ Ap, (d2 G col a : ℤ) * ((d2 G col a : ℤ) - (d1 G col a : ℤ)) = _
  rw [hBsub, hAsub]
  simp only [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sq_plus_abs_mul_eq_int (d1 G col x : ℤ) (d2 G col x : ℤ)]
  by_cases h1 : d2 G col x < d1 G col x
  · have h2 : ¬ d1 G col x < d2 G col x := by omega
    have hmax : max (d1 G col x : ℤ) (d2 G col x : ℤ) = (d1 G col x : ℤ) := max_eq_left (by omega)
    have habs : (Int.natAbs ((d1 G col x : ℤ) - (d2 G col x : ℤ)) : ℤ) = (d1 G col x : ℤ) - (d2 G col x : ℤ) :=
      Int.natAbs_of_nonneg (by omega)
    simp [h1, h2, hmax, habs]; ring
  · by_cases h2 : d1 G col x < d2 G col x
    · have hmax : max (d1 G col x : ℤ) (d2 G col x : ℤ) = (d2 G col x : ℤ) := max_eq_right (by omega)
      have habs : (Int.natAbs ((d1 G col x : ℤ) - (d2 G col x : ℤ)) : ℤ) = (d2 G col x : ℤ) - (d1 G col x : ℤ) := by
        rw [int_natAbs_of_nonpos (by omega)]; omega
      simp [h1, h2, hmax, habs]; ring
    · have heq : d1 G col x = d2 G col x := by omega
      simp [heq]

/-- Exact sum identity for the `2 * (3 * m)` half-neighborhood cuts (`OptHalfNS`).
    No `disjointBipartiteBound` hypothesis is required. -/
theorem optHalfNS_sum_eq {V : Type} [Fintype V] (G : SimpleGraph V) (col : V → Fin 3)
    (hcol : ∀ x y, G.Adj x y → col x ≠ col y) (m : ℕ) (hm : ∀ i : Fin 3, (cls col i).card = m) :
    2 * ∑ c : Fin 3, ∑ v ∈ cls col c,
        ((optHalfNS_A G col c v : ℤ) + (optHalfNS_B G col c v : ℤ)) =
      4 * (m : ℤ) * (G.edgeFinset.card : ℤ) -
        ((∑ x : V, ((d1 G col x : ℤ) - (d2 G col x : ℤ)) ^ 2) +
         (∑ x : V, ((d1 G col x : ℤ) + (d2 G col x : ℤ)) *
           (Int.natAbs ((d1 G col x : ℤ) - (d2 G col x : ℤ)) : ℤ))) -
        2 * optHalfNS_phi G col := by
  have hsplit : 2 * ∑ c : Fin 3, ∑ v ∈ cls col c,
      ((optHalfNS_A G col c v : ℤ) + (optHalfNS_B G col c v : ℤ)) =
      ∑ c : Fin 3,
        (2 * (m : ℤ) * ((edgeCountBetween G (cls col (c + 2)) (cls col c) : ℤ) +
            (edgeCountBetween G (cls col (c + 1)) (cls col c) : ℤ)) -
          (2 * ∑ b ∈ Bplus G col c, (d1 G col b : ℤ) * ((d1 G col b : ℤ) - (d2 G col b : ℤ)) +
           2 * ∑ a ∈ Aplus G col c, (d2 G col a : ℤ) * ((d2 G col a : ℤ) - (d1 G col a : ℤ))) -
          2 * ∑ v ∈ cls col c, ∑ z ∈ cls col c,
            (max 0 ((d2 G col z : ℤ) - (d1 G col z : ℤ) -
                2 * (degIn G ((Bplus G col c).filter (G.Adj v)) z : ℤ)) +
             max 0 ((d1 G col z : ℤ) - (d2 G col z : ℤ) -
                2 * (degIn G ((Aplus G col c).filter (G.Adj v)) z : ℤ)))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    have hpt : ∀ v ∈ cls col c,
        2 * ((optHalfNS_A G col c v : ℤ) + (optHalfNS_B G col c v : ℤ)) =
          (2 * (edgeCountBetween G (cls col (c + 2)) (cls col c) : ℤ) +
           2 * (edgeCountBetween G (cls col (c + 1)) (cls col c) : ℤ)) -
          (2 * ∑ b ∈ (Bplus G col c).filter (G.Adj v), ((d1 G col b : ℤ) - (d2 G col b : ℤ)) +
           2 * ∑ a ∈ (Aplus G col c).filter (G.Adj v), ((d2 G col a : ℤ) - (d1 G col a : ℤ))) -
          2 * ∑ z ∈ cls col c,
            (max 0 ((d2 G col z : ℤ) - (d1 G col z : ℤ) -
                2 * (degIn G ((Bplus G col c).filter (G.Adj v)) z : ℤ)) +
             max 0 ((d1 G col z : ℤ) - (d2 G col z : ℤ) -
                2 * (degIn G ((Aplus G col c).filter (G.Adj v)) z : ℤ))) := by
      intro v _
      have hA := two_mul_optHalfNS_A_eq G col c v
      have hB := two_mul_optHalfNS_B_eq G col c v
      rw [Finset.sum_add_distrib]
      linarith
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, hm c, nsmul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_Bplus_diff_eq, sum_Aplus_diff_eq]
    ring
  have hE : (G.edgeFinset.card : ℤ) =
      (edgeCountBetween G (cls col 0) (cls col 1) : ℤ) +
      (edgeCountBetween G (cls col 1) (cls col 2) : ℤ) +
      (edgeCountBetween G (cls col 2) (cls col 0) : ℤ) := by
    exact_mod_cast edgeFinset_card_three_part G (cls col 0) (cls col 1) (cls col 2)
      (cls_disjoint col (fin3_distinct 0).1)
      (cls_disjoint col (fin3_distinct 0).2.1)
      (cls_disjoint col (fin3_distinct 0).2.2)
      (cls_union col 0) (cls_indep hcol 0) (cls_indep hcol 1) (cls_indep hcol 2)
  have hedge_sum : ∑ c : Fin 3,
      2 * (m : ℤ) * ((edgeCountBetween G (cls col (c + 2)) (cls col c) : ℤ) +
          (edgeCountBetween G (cls col (c + 1)) (cls col c) : ℤ)) =
      4 * (m : ℤ) * (G.edgeFinset.card : ℤ) := by
    rw [sum_fin3]
    have h01 : (0 : Fin 3) + 1 = 1 := rfl
    have h02 : (0 : Fin 3) + 2 = 2 := rfl
    have h11 : (1 : Fin 3) + 1 = 2 := rfl
    have h12 : (1 : Fin 3) + 2 = 0 := rfl
    have h21 : (2 : Fin 3) + 1 = 0 := rfl
    have h22 : (2 : Fin 3) + 2 = 1 := rfl
    have c10 := edgeCountBetween_comm G (cls col 1) (cls col 0)
    have c21 := edgeCountBetween_comm G (cls col 2) (cls col 1)
    have c02 := edgeCountBetween_comm G (cls col 0) (cls col 2)
    rw [h01, h02, h11, h12, h21, h22]
    rw [c10, c21, c02, hE]
    ring
  have himb_sum : ∑ c : Fin 3,
      (2 * ∑ b ∈ Bplus G col c, (d1 G col b : ℤ) * ((d1 G col b : ℤ) - (d2 G col b : ℤ)) +
       2 * ∑ a ∈ Aplus G col c, (d2 G col a : ℤ) * ((d2 G col a : ℤ) - (d1 G col a : ℤ))) =
      ((∑ x : V, ((d1 G col x : ℤ) - (d2 G col x : ℤ)) ^ 2) +
       (∑ x : V, ((d1 G col x : ℤ) + (d2 G col x : ℤ)) *
         (Int.natAbs ((d1 G col x : ℤ) - (d2 G col x : ℤ)) : ℤ))) := by
    let fB : Fin 3 → ℤ := fun c =>
      2 * ∑ b ∈ Bplus G col c, (d1 G col b : ℤ) * ((d1 G col b : ℤ) - (d2 G col b : ℤ))
    let fA : Fin 3 → ℤ := fun c =>
      2 * ∑ a ∈ Aplus G col c, (d2 G col a : ℤ) * ((d2 G col a : ℤ) - (d1 G col a : ℤ))
    change ∑ c : Fin 3, (fB c + fA c) = _
    have hreidx : ∑ c : Fin 3, (fB c + fA c) = ∑ i : Fin 3, (fB (i + 1) + fA (i + 2)) := by
      rw [sum_fin3, sum_fin3]
      have h01 : (0 : Fin 3) + 1 = 1 := rfl
      have h02 : (0 : Fin 3) + 2 = 2 := rfl
      have h11 : (1 : Fin 3) + 1 = 2 := rfl
      have h12 : (1 : Fin 3) + 2 = 0 := rfl
      have h21 : (2 : Fin 3) + 1 = 0 := rfl
      have h22 : (2 : Fin 3) + 2 = 1 := rfl
      rw [h01, h02, h11, h12, h21, h22]
      ring
    rw [hreidx]
    have hcongr : ∑ i : Fin 3, (fB (i + 1) + fA (i + 2)) =
        ∑ i : Fin 3, ∑ x ∈ cls col i, (((d1 G col x : ℤ) - (d2 G col x : ℤ)) ^ 2 +
          ((d1 G col x : ℤ) + (d2 G col x : ℤ)) *
            (Int.natAbs ((d1 G col x : ℤ) - (d2 G col x : ℤ)) : ℤ)) :=
      Finset.sum_congr rfl fun i _ => sum_Bplus_Aplus_class_eq G col i
    rw [hcongr]
    simp only [Finset.sum_add_distrib]
    rw [← sum_univ_eq_sum_fin3_cls_Z col (fun x => ((d1 G col x : ℤ) - (d2 G col x : ℤ)) ^ 2),
      ← sum_univ_eq_sum_fin3_cls_Z col (fun x =>
        ((d1 G col x : ℤ) + (d2 G col x : ℤ)) *
          (Int.natAbs ((d1 G col x : ℤ) - (d2 G col x : ℤ)) : ℤ))]
  rw [← Finset.mul_sum] at hedge_sum
  rw [hsplit, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, hedge_sum, himb_sum]
  rfl

lemma max_zero_sum_le {ι : Type*} (S : Finset ι) (f : ι → ℤ) :
    max 0 (∑ x ∈ S, f x) ≤ ∑ x ∈ S, max 0 (f x) := by
  by_cases h : ∑ x ∈ S, f x ≤ 0
  · rw [max_eq_left h]
    exact Finset.sum_nonneg fun _ _ => le_max_left 0 _
  · rw [max_eq_right (le_of_not_ge h)]
    exact Finset.sum_le_sum fun x _ => le_max_right 0 _

lemma optHalfNS_phi_nonneg {V : Type} [Fintype V] (G : SimpleGraph V) (col : V → Fin 3) :
    0 ≤ optHalfNS_phi G col := by
  unfold optHalfNS_phi
  refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_
  exact add_nonneg (le_max_left 0 _) (le_max_left 0 _)

/-- Jensen lower bound on `optHalfNS_phi`: moving `∑_{v ∈ C}` inside `max 0` gives
    `optHalfNS_phi_jensen ≤ optHalfNS_phi`. -/
theorem optHalfNS_jensen_bound {V : Type} [Fintype V] (G : SimpleGraph V) (col : V → Fin 3)
    (m : ℕ) (hm : ∀ i : Fin 3, (cls col i).card = m) :
    optHalfNS_phi_jensen G col m ≤ optHalfNS_phi G col := by
  unfold optHalfNS_phi_jensen optHalfNS_phi
  refine Finset.sum_le_sum fun c _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [Finset.sum_add_distrib]
  have h1 : max 0 ((m : ℤ) * ((d2 G col z : ℤ) - (d1 G col z : ℤ)) -
        2 * ∑ x ∈ (Bplus G col c).filter (G.Adj z), (d1 G col x : ℤ)) ≤
      ∑ v ∈ cls col c, max 0 ((d2 G col z : ℤ) - (d1 G col z : ℤ) -
        2 * (degIn G ((Bplus G col c).filter (G.Adj v)) z : ℤ)) := by
    have hsum_deg : ∑ v ∈ cls col c, (degIn G ((Bplus G col c).filter (G.Adj v)) z : ℤ) =
        ∑ x ∈ (Bplus G col c).filter (G.Adj z), (d1 G col x : ℤ) := by
      have hcomm : ∀ v : V, (degIn G ((Bplus G col c).filter (G.Adj v)) z : ℤ) =
          ∑ x ∈ ((Bplus G col c).filter (G.Adj z)).filter (G.Adj v), (1 : ℤ) := by
        intro v
        unfold degIn
        rw [Finset.filter_comm]
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [Finset.sum_congr rfl fun v _ => hcomm v, sum_filter_adj_swap]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxB : x ∈ cls col (c + 2) := (Finset.mem_filter.1 (Finset.mem_filter.1 hx).1).1
      rw [← (fin3_step c).2.1, degIn_cls_eq_d1 G col hxB, mul_one]
    have hlin : ∑ v ∈ cls col c, ((d2 G col z : ℤ) - (d1 G col z : ℤ) -
          2 * (degIn G ((Bplus G col c).filter (G.Adj v)) z : ℤ)) =
        (m : ℤ) * ((d2 G col z : ℤ) - (d1 G col z : ℤ)) -
          2 * ∑ x ∈ (Bplus G col c).filter (G.Adj z), (d1 G col x : ℤ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, hm c, nsmul_eq_mul, ← Finset.mul_sum, hsum_deg]
    rw [← hlin]
    exact max_zero_sum_le (cls col c) _
  have h2 : max 0 ((m : ℤ) * ((d1 G col z : ℤ) - (d2 G col z : ℤ)) -
        2 * ∑ x ∈ (Aplus G col c).filter (G.Adj z), (d2 G col x : ℤ)) ≤
      ∑ v ∈ cls col c, max 0 ((d1 G col z : ℤ) - (d2 G col z : ℤ) -
        2 * (degIn G ((Aplus G col c).filter (G.Adj v)) z : ℤ)) := by
    have hsum_deg : ∑ v ∈ cls col c, (degIn G ((Aplus G col c).filter (G.Adj v)) z : ℤ) =
        ∑ x ∈ (Aplus G col c).filter (G.Adj z), (d2 G col x : ℤ) := by
      have hcomm : ∀ v : V, (degIn G ((Aplus G col c).filter (G.Adj v)) z : ℤ) =
          ∑ x ∈ ((Aplus G col c).filter (G.Adj z)).filter (G.Adj v), (1 : ℤ) := by
        intro v
        unfold degIn
        rw [Finset.filter_comm]
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [Finset.sum_congr rfl fun v _ => hcomm v, sum_filter_adj_swap]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxA : x ∈ cls col (c + 1) := (Finset.mem_filter.1 (Finset.mem_filter.1 hx).1).1
      rw [← (fin3_step c).2.2.1, degIn_cls_eq_d2 G col hxA, mul_one]
    have hlin : ∑ v ∈ cls col c, ((d1 G col z : ℤ) - (d2 G col z : ℤ) -
          2 * (degIn G ((Aplus G col c).filter (G.Adj v)) z : ℤ)) =
        (m : ℤ) * ((d1 G col z : ℤ) - (d2 G col z : ℤ)) -
          2 * ∑ x ∈ (Aplus G col c).filter (G.Adj z), (d2 G col x : ℤ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, hm c, nsmul_eq_mul, ← Finset.mul_sum, hsum_deg]
    rw [← hlin]
    exact max_zero_sum_le (cls col c) _
  exact add_le_add h1 h2

theorem erdos23_of_3col_balanced_optHalfNS {n m : ℕ} {V : Type} [Fintype V]
    (G : SimpleGraph V) (col : V → Fin 3) (hcol : ∀ x y, G.Adj x y → col x ≠ col y)
    (_hm_pos : 0 < m) (hsz : ∀ i : Fin 3, (cls col i).card = m)
    (hcov : 4 * (m : ℤ) * ((G.edgeFinset.card : ℤ) - 3 * (n : ℤ) ^ 2 - 3) <
      ((∑ x : V, ((d1 G col x : ℤ) - (d2 G col x : ℤ)) ^ 2) +
       (∑ x : V, ((d1 G col x : ℤ) + (d2 G col x : ℤ)) *
         (Int.natAbs ((d1 G col x : ℤ) - (d2 G col x : ℤ)) : ℤ))) +
      2 * optHalfNS_phi G col) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ n ^ 2 := by
  by_contra hfail
  push Not at hfail
  have hpt : ∀ c : Fin 3, ∀ v ∈ cls col c,
      2 * ((n : ℤ) ^ 2 + 1) ≤ (optHalfNS_A G col c v : ℤ) + (optHalfNS_B G col c v : ℤ) := by
    intro c v _
    obtain ⟨HA, hleA, hbipA, hcutA⟩ := optHalfNS_A_bipartite_le G col hcol c v
    obtain ⟨HB, hleB, hbipB, hcutB⟩ := optHalfNS_B_bipartite_le G col hcol c v
    have hcA : n ^ 2 + 1 ≤ optHalfNS_A G col c v := by have := hfail HA hleA hbipA; omega
    have hcB : n ^ 2 + 1 ≤ optHalfNS_B G col c v := by have := hfail HB hleB hbipB; omega
    exact_mod_cast (by omega : 2 * (n ^ 2 + 1) ≤ optHalfNS_A G col c v + optHalfNS_B G col c v)
  have hsum_le : 12 * (m : ℤ) * ((n : ℤ) ^ 2 + 1) ≤
      2 * ∑ c : Fin 3, ∑ v ∈ cls col c, ((optHalfNS_A G col c v : ℤ) + (optHalfNS_B G col c v : ℤ)) := by
    have hs := Finset.sum_le_sum fun c (_ : c ∈ (univ : Finset (Fin 3))) =>
      Finset.sum_le_sum fun v hv => hpt c v hv
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hsz, nsmul_eq_mul] at hs
    norm_num at hs
    linarith
  rw [optHalfNS_sum_eq G col hcol m hsz] at hsum_le
  linarith

theorem erdos23_of_3col_balanced_optHalfNS_jensen {n m : ℕ} {V : Type} [Fintype V]
    (G : SimpleGraph V) (col : V → Fin 3) (hcol : ∀ x y, G.Adj x y → col x ≠ col y)
    (hm_pos : 0 < m) (hsz : ∀ i : Fin 3, (cls col i).card = m)
    (hcov : 4 * (m : ℤ) * ((G.edgeFinset.card : ℤ) - 3 * (n : ℤ) ^ 2 - 3) <
      ((∑ x : V, ((d1 G col x : ℤ) - (d2 G col x : ℤ)) ^ 2) +
       (∑ x : V, ((d1 G col x : ℤ) + (d2 G col x : ℤ)) *
         (Int.natAbs ((d1 G col x : ℤ) - (d2 G col x : ℤ)) : ℤ))) +
      2 * optHalfNS_phi_jensen G col m) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ n ^ 2 := by
  have hj := optHalfNS_jensen_bound G col m hsz
  exact erdos23_of_3col_balanced_optHalfNS G col hcol hm_pos hsz (by linarith)

theorem erdos23_of_3col_balanced_I_plus_J_ge {n m : ℕ} {V : Type} [Fintype V]
    (G : SimpleGraph V) (col : V → Fin 3) (hcol : ∀ x y, G.Adj x y → col x ≠ col y)
    (hm_pos : 0 < m) (hsz : ∀ i : Fin 3, (cls col i).card = m)
    (hcov : 4 * (m : ℤ) * ((G.edgeFinset.card : ℤ) - 3 * (n : ℤ) ^ 2) ≤
      (∑ x : V, ((d1 G col x : ℤ) - (d2 G col x : ℤ)) ^ 2) +
      (∑ x : V, ((d1 G col x : ℤ) + (d2 G col x : ℤ)) *
        (Int.natAbs ((d1 G col x : ℤ) - (d2 G col x : ℤ)) : ℤ))) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ n ^ 2 := by
  have hmZ : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.2 hm_pos
  have hphi := optHalfNS_phi_nonneg G col
  exact erdos23_of_3col_balanced_optHalfNS G col hcol hm_pos hsz (by linarith)

/-! ## Section 4: hdisj I+J cap, C-reassignment, and threshold block bounds -/

noncomputable def optSingleNbhdSet {V : Type} [Fintype V] (G : SimpleGraph V) (col : V → Fin 3)
    (c : Fin 3) (u : V) : Finset V :=
  (Aplus G col c).filter (G.Adj u) ∪ (Bplus G col c).filter (G.Adj u)

noncomputable def optSingleNbhdScore {V : Type} [Fintype V] (G : SimpleGraph V) (col : V → Fin 3)
    (c : Fin 3) (u : V) : ℕ :=
  let T := optSingleNbhdSet G col c u
  edgeCountBetween G T (cls col c) +
    edgeCountBetween G (cls col (c + 1) \ T) (cls col (c + 2) \ T)

lemma optSingleNbhdSet_indep {V : Type} [Fintype V] (G : SimpleGraph V) (hG : G.CliqueFree 3)
    (col : V → Fin 3) (c : Fin 3) (u : V) :
    ∀ x ∈ optSingleNbhdSet G col c u, ∀ y ∈ optSingleNbhdSet G col c u, ¬ G.Adj x y := by
  have hsub : optSingleNbhdSet G col c u ⊆ G.neighborFinset u := by
    intro x hx
    rw [optSingleNbhdSet, Finset.mem_union] at hx
    rcases hx with hx | hx <;> exact (mem_neighborFinset G u x).2 (Finset.mem_filter.1 hx).2
  exact fun x hx y hy => neighborFinset_indep G hG u x (hsub hx) y (hsub hy)

lemma optSingleNbhdSet_disjoint_cls {V : Type} [Fintype V] (G : SimpleGraph V) (col : V → Fin 3)
    (c : Fin 3) (u : V) : Disjoint (optSingleNbhdSet G col c u) (cls col c) := by
  obtain ⟨hc01, hc02, _⟩ := fin3_distinct c
  have h1 : Disjoint ((Aplus G col c).filter (G.Adj u)) (cls col c) :=
    Finset.disjoint_of_subset_left
      (Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      (cls_disjoint col hc01.symm)
  have h2 : Disjoint ((Bplus G col c).filter (G.Adj u)) (cls col c) :=
    Finset.disjoint_of_subset_left
      (Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      (cls_disjoint col hc02.symm)
  exact Finset.disjoint_union_left.2 ⟨h1, h2⟩

theorem independent_color_move_bound {V : Type} [Fintype V] (G : SimpleGraph V) (n : ℕ)
    (col : V → Fin 3) (hcol : ∀ x y, G.Adj x y → col x ≠ col y)
    (hblocks : disjointBipartiteBound G n) (c : Fin 3) (S0 : Finset V)
    (h01 : Disjoint S0 (cls col c)) (hS : ∀ x ∈ S0, ∀ y ∈ S0, ¬ G.Adj x y) :
    2 * n ^ 2 + 1 + edgeCountBetween G S0 (cls col c) +
      edgeCountBetween G (cls col (c + 1) \ S0) (cls col (c + 2) \ S0) <
      G.edgeFinset.card := by
  set S1 := cls col c
  set S2 := cls col (c + 1) \ S0
  set S3 := cls col (c + 2) \ S0
  obtain ⟨hc01, hc02, hc12⟩ := fin3_distinct c
  have h23 : Disjoint S2 S3 :=
    Finset.disjoint_of_subset_left Finset.sdiff_subset
      (Finset.disjoint_of_subset_right Finset.sdiff_subset (cls_disjoint col hc12))
  have h12 : Disjoint S1 S2 :=
    Finset.disjoint_of_subset_right Finset.sdiff_subset (cls_disjoint col hc01)
  have h13 : Disjoint S1 S3 :=
    Finset.disjoint_of_subset_right Finset.sdiff_subset (cls_disjoint col hc02)
  have hd : Disjoint (S0 ∪ S1) (S2 ∪ S3) :=
    Finset.disjoint_union_left.2
      ⟨Finset.disjoint_union_right.2 ⟨disjoint_sdiff_self_right, disjoint_sdiff_self_right⟩,
       Finset.disjoint_union_right.2 ⟨h12, h13⟩⟩
  have h4 := disjoint_bipartite_four_sides G n hblocks S0 S1 S2 S3 h01 h23 hd
    hS (cls_indep hcol c)
    (fun x hx y hy => cls_indep hcol (c + 1) x (Finset.mem_sdiff.1 hx).1
      y (Finset.mem_sdiff.1 hy).1)
    (fun x hx y hy => cls_indep hcol (c + 2) x (Finset.mem_sdiff.1 hx).1
      y (Finset.mem_sdiff.1 hy).1)
  omega

theorem opt_single_nbhd_bound {V : Type} [Fintype V] (G : SimpleGraph V) (n : ℕ)
    (hG : G.CliqueFree 3) (col : V → Fin 3) (hcol : ∀ x y, G.Adj x y → col x ≠ col y)
    (hblocks : disjointBipartiteBound G n) (c : Fin 3) (u : V) :
    2 * n ^ 2 + 1 + optSingleNbhdScore G col c u < G.edgeFinset.card := by
  unfold optSingleNbhdScore
  dsimp only
  have h := independent_color_move_bound G n col hcol hblocks c (optSingleNbhdSet G col c u)
    (optSingleNbhdSet_disjoint_cls G col c u) (optSingleNbhdSet_indep G hG col c u)
  omega

lemma independent_color_move_score_eq {V : Type} [Fintype V] (G : SimpleGraph V)
    (A B C T : Finset V) (hT : ∀ x ∈ T, ∀ y ∈ T, ¬ G.Adj x y) :
    edgeCountBetween G T C + edgeCountBetween G (A \ T) (B \ T) +
      (∑ x ∈ A ∩ T, degIn G B x) + (∑ y ∈ B ∩ T, degIn G A y) =
      edgeCountBetween G A B + ∑ x ∈ T, degIn G C x := by
  have hA : (A \ T) ∪ (A ∩ T) = A := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hB : (B \ T) ∪ (B ∩ T) = B := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hdisj (X : Finset V) : Disjoint (X \ T) (X ∩ T) :=
    Finset.disjoint_left.2 fun _ hx hy => (Finset.mem_sdiff.1 hx).2 (Finset.mem_inter.1 hy).2
  have hzero : edgeCountBetween G (A ∩ T) (B ∩ T) = 0 :=
    edgeCountBetween_zero_of_indep G _ _
      fun x hx y hy => hT x (Finset.mem_inter.1 hx).2 y (Finset.mem_inter.1 hy).2
  have hsplit : edgeCountBetween G A B =
      edgeCountBetween G (A \ T) (B \ T) + edgeCountBetween G (A \ T) (B ∩ T) +
        edgeCountBetween G (A ∩ T) B := by
    rw [← edgeCountBetween_union_right G _ _ _ (hdisj B), hB,
      ← edgeCountBetween_union_left G _ _ _ (hdisj A), hA]
  have hright : edgeCountBetween G A (B ∩ T) = edgeCountBetween G (A \ T) (B ∩ T) := by
    conv_lhs => rw [← hA, edgeCountBetween_union_left G _ _ _ (hdisj A), hzero, add_zero]
  rw [← edgeCountBetween_eq_sum_degIn_left, ← edgeCountBetween_eq_sum_degIn_right G A,
    ← edgeCountBetween_eq_sum_degIn_left, hright, hsplit]
  omega

lemma opt_single_nbhd_score_eq {V : Type} [Fintype V] (G : SimpleGraph V)
    (hG : G.CliqueFree 3) (col : V → Fin 3) (c : Fin 3) (u : V) :
    (optSingleNbhdScore G col c u : ℤ) =
      (edgeCountBetween G (cls col (c + 1)) (cls col (c + 2)) : ℤ) +
        (∑ a ∈ (Aplus G col c).filter (G.Adj u), ((d2 G col a : ℤ) - (d1 G col a : ℤ))) +
        (∑ b ∈ (Bplus G col c).filter (G.Adj u), ((d1 G col b : ℤ) - (d2 G col b : ℤ))) := by
  let A := cls col (c + 1)
  let B := cls col (c + 2)
  let C := cls col c
  let TA := (Aplus G col c).filter (G.Adj u)
  let TB := (Bplus G col c).filter (G.Adj u)
  let T := optSingleNbhdSet G col c u
  obtain ⟨_, _, hc12⟩ := fin3_distinct c
  have hAB : Disjoint A B := cls_disjoint col hc12
  have hTA_A : TA ⊆ A := Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hTB_B : TB ⊆ B := Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hdisjT : Disjoint TA TB :=
    Finset.disjoint_of_subset_left hTA_A (Finset.disjoint_of_subset_right hTB_B hAB)
  have hAT : A ∩ T = TA := by
    ext x; simp only [Finset.mem_inter, T, optSingleNbhdSet, Finset.mem_union]
    constructor
    · rintro ⟨_, hxA | hxB⟩
      · exact hxA
      · exfalso; exact Finset.disjoint_left.1 hAB ‹x ∈ A› (hTB_B hxB)
    · intro hx; exact ⟨hTA_A hx, Or.inl hx⟩
  have hBT : B ∩ T = TB := by
    ext x; simp only [Finset.mem_inter, T, optSingleNbhdSet, Finset.mem_union]
    constructor
    · rintro ⟨_, hxA | hxB⟩
      · exfalso; exact Finset.disjoint_left.1 hAB (hTA_A hxA) ‹x ∈ B›
      · exact hxB
    · intro hx; exact ⟨hTB_B hx, Or.inr hx⟩
  have hid := independent_color_move_score_eq G A B C T (optSingleNbhdSet_indep G hG col c u)
  rw [hAT, hBT] at hid
  have hTC : ∑ x ∈ T, degIn G C x = (∑ a ∈ TA, d2 G col a) + (∑ b ∈ TB, d1 G col b) := by
    change ∑ x ∈ TA ∪ TB, degIn G C x = _
    rw [Finset.sum_union hdisjT]
    have h1 : ∑ a ∈ TA, degIn G C a = ∑ a ∈ TA, d2 G col a := Finset.sum_congr rfl fun a ha => by
      change degIn G (cls col c) a = _; rw [← (fin3_step c).2.2.1]; exact degIn_cls_eq_d2 G col (hTA_A ha)
    have h2 : ∑ b ∈ TB, degIn G C b = ∑ b ∈ TB, d1 G col b := Finset.sum_congr rfl fun b hb => by
      change degIn G (cls col c) b = _; rw [← (fin3_step c).2.1]; exact degIn_cls_eq_d1 G col (hTB_B hb)
    rw [h1, h2]
  have hTAB : ∑ x ∈ TA, degIn G B x = ∑ x ∈ TA, d1 G col x := Finset.sum_congr rfl fun a ha => by
    change degIn G (cls col (c + 2)) a = _; rw [← (fin3_step c).1]; exact degIn_cls_eq_d1 G col (hTA_A ha)
  have hTBA : ∑ y ∈ TB, degIn G A y = ∑ y ∈ TB, d2 G col y := Finset.sum_congr rfl fun b hb => by
    change degIn G (cls col (c + 1)) b = _; rw [← (fin3_step c).2.2.2]; exact degIn_cls_eq_d2 G col (hTB_B hb)
  have hidZ : (edgeCountBetween G T C + edgeCountBetween G (A \ T) (B \ T) : ℤ) +
      (∑ x ∈ TA, (d1 G col x : ℤ)) + (∑ y ∈ TB, (d2 G col y : ℤ)) =
      (edgeCountBetween G A B : ℤ) + (∑ a ∈ TA, (d2 G col a : ℤ)) + (∑ b ∈ TB, (d1 G col b : ℤ)) := by
    rw [hTAB, hTBA, hTC] at hid
    have := congrArg (Nat.cast (R := ℤ)) hid
    push_cast at this
    linarith
  change ((edgeCountBetween G T C + edgeCountBetween G (A \ T) (B \ T) : ℕ) : ℤ) = _
  simp only [Finset.sum_sub_distrib]
  push_cast at hidZ ⊢
  linarith

/-- Stronger Leaf 3 imbalance cap using both `(d1 - d2)^2` and `(d1 + d2)*|d1 - d2|`:
    `I + J + 12 m n² + 12 m ≤ 4 m E`. -/
theorem balanced_leaf3_I_plus_J_bound {V : Type} [Fintype V] (G : SimpleGraph V) (n : ℕ)
    (hG : G.CliqueFree 3) (col : V → Fin 3) (hcol : ∀ x y, G.Adj x y → col x ≠ col y)
    (hblocks : disjointBipartiteBound G n)
    (m : ℕ) (hm : ∀ i : Fin 3, (cls col i).card = m) :
    ((∑ x : V, ((d1 G col x : ℤ) - (d2 G col x : ℤ)) ^ 2) +
     (∑ x : V, ((d1 G col x : ℤ) + (d2 G col x : ℤ)) *
       (Int.natAbs ((d1 G col x : ℤ) - (d2 G col x : ℤ)) : ℤ))) +
      12 * (m : ℤ) * (n : ℤ) ^ 2 + 12 * (m : ℤ) ≤
    4 * (m : ℤ) * (G.edgeFinset.card : ℤ) := by
  have hpt : ∀ c : Fin 3, ∀ u ∈ cls col c,
      2 * (n : ℤ) ^ 2 + 2 + (optSingleNbhdScore G col c u : ℤ) ≤ (G.edgeFinset.card : ℤ) := by
    intro c u _
    have hu := opt_single_nbhd_bound G n hG col hcol hblocks c u
    exact_mod_cast (by omega : 2 * n ^ 2 + 2 + optSingleNbhdScore G col c u ≤ G.edgeFinset.card)
  have hsum := Finset.sum_le_sum fun c (_ : c ∈ (univ : Finset (Fin 3))) =>
    Finset.sum_le_sum fun u hu => hpt c u hu
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    hm, nsmul_eq_mul, Nat.cast_ofNat] at hsum
  have hcls : ∀ c : Fin 3, ∑ u ∈ cls col c, (optSingleNbhdScore G col c u : ℤ) =
      (m : ℤ) * (edgeCountBetween G (cls col (c + 1)) (cls col (c + 2)) : ℤ) +
      ∑ a ∈ Aplus G col c, (d2 G col a : ℤ) * ((d2 G col a : ℤ) - (d1 G col a : ℤ)) +
      ∑ b ∈ Bplus G col c, (d1 G col b : ℤ) * ((d1 G col b : ℤ) - (d2 G col b : ℤ)) := by
    intro c
    have hcongr : ∑ u ∈ cls col c, (optSingleNbhdScore G col c u : ℤ) =
        ∑ u ∈ cls col c, ((edgeCountBetween G (cls col (c + 1)) (cls col (c + 2)) : ℤ) +
          ∑ a ∈ (Aplus G col c).filter (G.Adj u), ((d2 G col a : ℤ) - (d1 G col a : ℤ)) +
          ∑ b ∈ (Bplus G col c).filter (G.Adj u), ((d1 G col b : ℤ) - (d2 G col b : ℤ))) :=
      Finset.sum_congr rfl fun u _ => opt_single_nbhd_score_eq G hG col c u
    rw [hcongr]
    simp only [Finset.sum_add_distrib, Finset.sum_const, hm c, nsmul_eq_mul]
    rw [sum_Aplus_diff_eq, sum_Bplus_diff_eq]
  have hE : (G.edgeFinset.card : ℤ) =
      (edgeCountBetween G (cls col 0) (cls col 1) : ℤ) +
      (edgeCountBetween G (cls col 1) (cls col 2) : ℤ) +
      (edgeCountBetween G (cls col 2) (cls col 0) : ℤ) := by
    exact_mod_cast edgeFinset_card_three_part G (cls col 0) (cls col 1) (cls col 2)
      (cls_disjoint col (fin3_distinct 0).1)
      (cls_disjoint col (fin3_distinct 0).2.1)
      (cls_disjoint col (fin3_distinct 0).2.2)
      (cls_union col 0) (cls_indep hcol 0) (cls_indep hcol 1) (cls_indep hcol 2)
  have hsum_edges : ∑ c : Fin 3, (m : ℤ) * (edgeCountBetween G (cls col (c + 1)) (cls col (c + 2)) : ℤ) =
      (m : ℤ) * (G.edgeFinset.card : ℤ) := by
    rw [sum_fin3]
    have h01 : (0 : Fin 3) + 1 = 1 := rfl
    have h02 : (0 : Fin 3) + 2 = 2 := rfl
    have h11 : (1 : Fin 3) + 1 = 2 := rfl
    have h12 : (1 : Fin 3) + 2 = 0 := rfl
    have h21 : (2 : Fin 3) + 1 = 0 := rfl
    have h22 : (2 : Fin 3) + 2 = 1 := rfl
    rw [h01, h02, h11, h12, h21, h22, hE]
    ring
  have himb_sum : ∑ c : Fin 3,
      (2 * ∑ a ∈ Aplus G col c, (d2 G col a : ℤ) * ((d2 G col a : ℤ) - (d1 G col a : ℤ)) +
       2 * ∑ b ∈ Bplus G col c, (d1 G col b : ℤ) * ((d1 G col b : ℤ) - (d2 G col b : ℤ))) =
      ((∑ x : V, ((d1 G col x : ℤ) - (d2 G col x : ℤ)) ^ 2) +
       (∑ x : V, ((d1 G col x : ℤ) + (d2 G col x : ℤ)) *
         (Int.natAbs ((d1 G col x : ℤ) - (d2 G col x : ℤ)) : ℤ))) := by
    let fB : Fin 3 → ℤ := fun c =>
      2 * ∑ b ∈ Bplus G col c, (d1 G col b : ℤ) * ((d1 G col b : ℤ) - (d2 G col b : ℤ))
    let fA : Fin 3 → ℤ := fun c =>
      2 * ∑ a ∈ Aplus G col c, (d2 G col a : ℤ) * ((d2 G col a : ℤ) - (d1 G col a : ℤ))
    change ∑ c : Fin 3, (fA c + fB c) = _
    have hreidx : ∑ c : Fin 3, (fA c + fB c) = ∑ i : Fin 3, (fB (i + 1) + fA (i + 2)) := by
      rw [sum_fin3, sum_fin3]
      have h01 : (0 : Fin 3) + 1 = 1 := rfl
      have h02 : (0 : Fin 3) + 2 = 2 := rfl
      have h11 : (1 : Fin 3) + 1 = 2 := rfl
      have h12 : (1 : Fin 3) + 2 = 0 := rfl
      have h21 : (2 : Fin 3) + 1 = 0 := rfl
      have h22 : (2 : Fin 3) + 2 = 1 := rfl
      rw [h01, h02, h11, h12, h21, h22]
      ring
    rw [hreidx]
    have hcongr : ∑ i : Fin 3, (fB (i + 1) + fA (i + 2)) =
        ∑ i : Fin 3, ∑ x ∈ cls col i, (((d1 G col x : ℤ) - (d2 G col x : ℤ)) ^ 2 +
          ((d1 G col x : ℤ) + (d2 G col x : ℤ)) *
            (Int.natAbs ((d1 G col x : ℤ) - (d2 G col x : ℤ)) : ℤ)) :=
      Finset.sum_congr rfl fun i _ => sum_Bplus_Aplus_class_eq G col i
    rw [hcongr]
    simp only [Finset.sum_add_distrib]
    rw [← sum_univ_eq_sum_fin3_cls_Z col (fun x => ((d1 G col x : ℤ) - (d2 G col x : ℤ)) ^ 2),
      ← sum_univ_eq_sum_fin3_cls_Z col (fun x =>
        ((d1 G col x : ℤ) + (d2 G col x : ℤ)) *
          (Int.natAbs ((d1 G col x : ℤ) - (d2 G col x : ℤ)) : ℤ))]
  have hsum_all : ∑ c : Fin 3, ∑ u ∈ cls col c, (optSingleNbhdScore G col c u : ℤ) =
      (m : ℤ) * (G.edgeFinset.card : ℤ) +
      ∑ c : Fin 3,
        (∑ a ∈ Aplus G col c, (d2 G col a : ℤ) * ((d2 G col a : ℤ) - (d1 G col a : ℤ)) +
         ∑ b ∈ Bplus G col c, (d1 G col b : ℤ) * ((d1 G col b : ℤ) - (d2 G col b : ℤ))) := by
    rw [Finset.sum_congr rfl fun c _ => hcls c]
    simp only [Finset.sum_add_distrib, add_assoc]
    rw [hsum_edges]
  have hmul : 2 * ∑ c : Fin 3, ∑ u ∈ cls col c, (optSingleNbhdScore G col c u : ℤ) =
      2 * (m : ℤ) * (G.edgeFinset.card : ℤ) +
      ((∑ x : V, ((d1 G col x : ℤ) - (d2 G col x : ℤ)) ^ 2) +
       (∑ x : V, ((d1 G col x : ℤ) + (d2 G col x : ℤ)) *
         (Int.natAbs ((d1 G col x : ℤ) - (d2 G col x : ℤ)) : ℤ))) := by
    rw [hsum_all, mul_add, ← himb_sum, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun c _ => by ring
  linarith [hsum, hmul]

theorem not_balanced_leaf3_of_high_I_plus_J {V : Type} [Fintype V] (G : SimpleGraph V) (n : ℕ)
    (hG : G.CliqueFree 3) (col : V → Fin 3) (hcol : ∀ x y, G.Adj x y → col x ≠ col y)
    (hblocks : disjointBipartiteBound G n) (m : ℕ) (hm : ∀ i : Fin 3, (cls col i).card = m)
    (hhigh : 4 * (m : ℤ) * (G.edgeFinset.card : ℤ) <
      ((∑ x : V, ((d1 G col x : ℤ) - (d2 G col x : ℤ)) ^ 2) +
       (∑ x : V, ((d1 G col x : ℤ) + (d2 G col x : ℤ)) *
         (Int.natAbs ((d1 G col x : ℤ) - (d2 G col x : ℤ)) : ℤ))) +
      12 * (m : ℤ) * (n : ℤ) ^ 2 + 12 * (m : ℤ)) :
    False := by
  have hle := balanced_leaf3_I_plus_J_bound G n hG col hcol hblocks m hm
  linarith

theorem balanced_leaf3_imbalance_bound_of_I_plus_J {V : Type} [Fintype V] (G : SimpleGraph V)
    (n : ℕ) (hG : G.CliqueFree 3) (col : V → Fin 3) (hcol : ∀ x y, G.Adj x y → col x ≠ col y)
    (hblocks : disjointBipartiteBound G n) (m : ℕ) (hm : ∀ i : Fin 3, (cls col i).card = m) :
    (∑ x : V, ((d1 G col x : ℤ) - (d2 G col x : ℤ)) ^ 2) +
      6 * (m : ℤ) * (n : ℤ) ^ 2 + 6 * (m : ℤ) ≤
    2 * (m : ℤ) * (G.edgeFinset.card : ℤ) := by
  have hI_le_J : ∑ x : V, ((d1 G col x : ℤ) - (d2 G col x : ℤ)) ^ 2 ≤
      ∑ x : V, ((d1 G col x : ℤ) + (d2 G col x : ℤ)) *
        (Int.natAbs ((d1 G col x : ℤ) - (d2 G col x : ℤ)) : ℤ) := by
    refine Finset.sum_le_sum fun x _ => ?_
    have hnat : (Int.natAbs ((d1 G col x : ℤ) - (d2 G col x : ℤ)) : ℤ) ≤
        (d1 G col x : ℤ) + (d2 G col x : ℤ) := by
      by_cases h : d2 G col x ≤ d1 G col x
      · rw [Int.natAbs_of_nonneg (by omega)]; omega
      · rw [int_natAbs_of_nonpos (by omega)]; omega
    have hsq : ((d1 G col x : ℤ) - (d2 G col x : ℤ)) ^ 2 =
        (Int.natAbs ((d1 G col x : ℤ) - (d2 G col x : ℤ)) : ℤ) *
          (Int.natAbs ((d1 G col x : ℤ) - (d2 G col x : ℤ)) : ℤ) := by
      by_cases h : d2 G col x ≤ d1 G col x
      · rw [Int.natAbs_of_nonneg (by omega)]; ring
      · rw [int_natAbs_of_nonpos (by omega)]; ring
    rw [hsq]
    exact mul_le_mul_of_nonneg_right hnat (Int.natCast_nonneg _)
  have hle := balanced_leaf3_I_plus_J_bound G n hG col hcol hblocks m hm
  linarith

noncomputable def reassignGain {V : Type} [Fintype V] (G : SimpleGraph V) (S0 A' B' : Finset V)
    (z : V) : ℕ :=
  max (degIn G S0 z)
    (max (if degIn G A' z = 0 then degIn G B' z else 0)
         (if degIn G B' z = 0 then degIn G A' z else 0))

/-- Moving an independent set `S0` disjoint from `cls col c`, while also reassigning every
    vertex `z ∈ cls col c` into `A \ S0` (when `z` has no neighbors there) or `B \ S0`
    (when `z` has no neighbors there) whenever doing so increases kept edges. -/
theorem independent_color_move_reassign_bound {V : Type} [Fintype V] (G : SimpleGraph V) (n : ℕ)
    (col : V → Fin 3) (hcol : ∀ x y, G.Adj x y → col x ≠ col y)
    (hblocks : disjointBipartiteBound G n) (c : Fin 3) (S0 : Finset V)
    (h01 : Disjoint S0 (cls col c)) (hS : ∀ x ∈ S0, ∀ y ∈ S0, ¬ G.Adj x y) :
    let A' := cls col (c + 1) \ S0
    let B' := cls col (c + 2) \ S0
    2 * n ^ 2 + 1 + edgeCountBetween G A' B' + ∑ z ∈ cls col c, reassignGain G S0 A' B' z <
      G.edgeFinset.card := by
  intro A' B'
  set C := cls col c
  set CA := C.filter (fun z => degIn G A' z = 0 ∧ degIn G S0 z < degIn G B' z)
  set CB := (C \ CA).filter (fun z => degIn G B' z = 0 ∧ degIn G S0 z < degIn G A' z)
  set CS := (C \ CA) \ CB
  obtain ⟨hc01, hc02, hc12⟩ := fin3_distinct c
  have hCA_C : CA ⊆ C := Finset.filter_subset _ _
  have hCB_C : CB ⊆ C := Finset.Subset.trans (Finset.filter_subset _ _) Finset.sdiff_subset
  have hCS_C : CS ⊆ C := Finset.Subset.trans Finset.sdiff_subset Finset.sdiff_subset
  have hCA_CB : Disjoint CA CB :=
    Finset.disjoint_of_subset_right (Finset.filter_subset _ _) disjoint_sdiff_self_right
  have hCS_CA : Disjoint CS CA :=
    Finset.disjoint_of_subset_left Finset.sdiff_subset disjoint_sdiff_self_left
  have hCS_CB : Disjoint CS CB := disjoint_sdiff_self_left
  have hAB : Disjoint A' B' :=
    Finset.disjoint_of_subset_left Finset.sdiff_subset (Finset.disjoint_of_subset_right Finset.sdiff_subset (cls_disjoint col hc12))
  have hAC : Disjoint A' C := Finset.disjoint_of_subset_left Finset.sdiff_subset (cls_disjoint col hc01).symm
  have hBC : Disjoint B' C := Finset.disjoint_of_subset_left Finset.sdiff_subset (cls_disjoint col hc02).symm
  have h01' : Disjoint S0 CS := Finset.disjoint_of_subset_right hCS_C h01
  have h23 : Disjoint (A' ∪ CA) (B' ∪ CB) := by
    refine Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_right.2 ⟨hAB, ?_⟩,
      Finset.disjoint_union_right.2 ⟨?_, hCA_CB⟩⟩
    · exact Finset.disjoint_of_subset_right hCB_C hAC
    · exact Finset.disjoint_of_subset_left hCA_C hBC.symm
  have hd : Disjoint (S0 ∪ CS) ((A' ∪ CA) ∪ (B' ∪ CB)) := by
    refine Finset.disjoint_union_left.2 ⟨?_, ?_⟩
    · refine Finset.disjoint_union_right.2 ⟨Finset.disjoint_union_right.2
        ⟨disjoint_sdiff_self_right, Finset.disjoint_of_subset_right hCA_C h01⟩,
        Finset.disjoint_union_right.2 ⟨disjoint_sdiff_self_right, Finset.disjoint_of_subset_right hCB_C h01⟩⟩
    · refine Finset.disjoint_union_right.2 ⟨Finset.disjoint_union_right.2
        ⟨Finset.disjoint_of_subset_left hCS_C hAC.symm, hCS_CA⟩,
        Finset.disjoint_union_right.2 ⟨Finset.disjoint_of_subset_left hCS_C hBC.symm, hCS_CB⟩⟩
  have hiCS : ∀ x ∈ CS, ∀ y ∈ CS, ¬ G.Adj x y := fun x hx y hy => cls_indep hcol c x (hCS_C hx) y (hCS_C hy)
  have hi2 : ∀ x ∈ A' ∪ CA, ∀ y ∈ A' ∪ CA, ¬ G.Adj x y := by
    intro x hx y hy hadj
    rcases Finset.mem_union.1 hx with hxA | hxC <;> rcases Finset.mem_union.1 hy with hyA | hyC
    · exact cls_indep hcol (c + 1) x (Finset.sdiff_subset hxA) y (Finset.sdiff_subset hyA) hadj
    · have h0 : degIn G A' y = 0 := (Finset.mem_filter.1 hyC).2.1
      have hne : (A'.filter (G.Adj y)).Nonempty := ⟨x, Finset.mem_filter.2 ⟨hxA, hadj.symm⟩⟩
      have : 0 < degIn G A' y := Finset.card_pos.2 hne
      omega
    · have h0 : degIn G A' x = 0 := (Finset.mem_filter.1 hxC).2.1
      have hne : (A'.filter (G.Adj x)).Nonempty := ⟨y, Finset.mem_filter.2 ⟨hyA, hadj⟩⟩
      have : 0 < degIn G A' x := Finset.card_pos.2 hne
      omega
    · exact cls_indep hcol c x (hCA_C hxC) y (hCA_C hyC) hadj
  have hi3 : ∀ x ∈ B' ∪ CB, ∀ y ∈ B' ∪ CB, ¬ G.Adj x y := by
    intro x hx y hy hadj
    rcases Finset.mem_union.1 hx with hxB | hxC <;> rcases Finset.mem_union.1 hy with hyB | hyC
    · exact cls_indep hcol (c + 2) x (Finset.sdiff_subset hxB) y (Finset.sdiff_subset hyB) hadj
    · have h0 : degIn G B' y = 0 := (Finset.mem_filter.1 hyC).2.1
      have hne : (B'.filter (G.Adj y)).Nonempty := ⟨x, Finset.mem_filter.2 ⟨hxB, hadj.symm⟩⟩
      have : 0 < degIn G B' y := Finset.card_pos.2 hne
      omega
    · have h0 : degIn G B' x = 0 := (Finset.mem_filter.1 hxC).2.1
      have hne : (B'.filter (G.Adj x)).Nonempty := ⟨y, Finset.mem_filter.2 ⟨hyB, hadj⟩⟩
      have : 0 < degIn G B' x := Finset.card_pos.2 hne
      omega
    · exact cls_indep hcol c x (hCB_C hxC) y (hCB_C hyC) hadj
  have h4 := disjoint_bipartite_four_sides G n hblocks S0 CS (A' ∪ CA) (B' ∪ CB) h01' h23 hd hS hiCS hi2 hi3
  have hS0_CS : edgeCountBetween G S0 CS = ∑ z ∈ CS, degIn G S0 z :=
    edgeCountBetween_eq_sum_degIn_right G S0 CS
  have hCACB_zero : edgeCountBetween G CA CB = 0 :=
    edgeCountBetween_zero_of_indep G CA CB fun x hx y hy => cls_indep hcol c x (hCA_C hx) y (hCB_C hy)
  have hmain_split : edgeCountBetween G (A' ∪ CA) (B' ∪ CB) =
      edgeCountBetween G A' B' + (∑ z ∈ CB, degIn G A' z) + (∑ z ∈ CA, degIn G B' z) := by
    rw [edgeCountBetween_union_left G A' CA (B' ∪ CB) (Finset.disjoint_of_subset_right hCA_C hAC),
      edgeCountBetween_union_right G A' B' CB (Finset.disjoint_of_subset_right hCB_C hBC),
      edgeCountBetween_union_right G CA B' CB (Finset.disjoint_of_subset_right hCB_C hBC),
      hCACB_zero, add_zero,
      edgeCountBetween_eq_sum_degIn_right G A' CB,
      edgeCountBetween_eq_sum_degIn_left G CA B']
  have hun : CS ∪ CB ∪ CA = C := by
    ext z; simp only [Finset.mem_union, CS, CB, Finset.mem_sdiff]; tauto
  have hdj1 : Disjoint CS CB := hCS_CB
  have hdj2 : Disjoint (CS ∪ CB) CA :=
    Finset.disjoint_union_left.2 ⟨hCS_CA, hCA_CB.symm⟩
  have hsum_gain : ∑ z ∈ C, reassignGain G S0 A' B' z =
      (∑ z ∈ CS, degIn G S0 z) + (∑ z ∈ CB, degIn G A' z) + (∑ z ∈ CA, degIn G B' z) := by
    rw [← hun, Finset.sum_union hdj2, Finset.sum_union hdj1]
    congr 1; congr 1
    · refine Finset.sum_congr rfl fun z hz => ?_
      have hnotCA : z ∉ CA := (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hz).1).2
      have hnotCB : z ∉ CB := (Finset.mem_sdiff.1 hz).2
      have hzC : z ∈ C := (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hz).1).1
      unfold reassignGain
      have hle1 : (if degIn G A' z = 0 then degIn G B' z else 0) ≤ degIn G S0 z := by
        split_ifs with h0
        · by_contra hlt; apply hnotCA; exact Finset.mem_filter.2 ⟨hzC, h0, by omega⟩
        · exact Nat.zero_le _
      have hle2 : (if degIn G B' z = 0 then degIn G A' z else 0) ≤ degIn G S0 z := by
        split_ifs with h0
        · by_contra hlt; apply hnotCB
          exact Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨hzC, hnotCA⟩, h0, by omega⟩
        · exact Nat.zero_le _
      omega
    · refine Finset.sum_congr rfl fun z hz => ?_
      have hfz := (Finset.mem_filter.1 hz).2
      unfold reassignGain
      have h1 : (if degIn G A' z = 0 then degIn G B' z else 0) = 0 := by
        split_ifs; exact hfz.1; rfl
      rw [h1, if_pos hfz.1]
      omega
    · refine Finset.sum_congr rfl fun z hz => ?_
      have hfz := (Finset.mem_filter.1 hz).2
      unfold reassignGain
      have h2 : (if degIn G B' z = 0 then degIn G A' z else 0) = 0 := by
        split_ifs; omega; rfl
      rw [h2, if_pos hfz.1]
      omega
  rw [hS0_CS, hmain_split] at h4
  omega

theorem opt_single_nbhd_reassign_bound {V : Type} [Fintype V] (G : SimpleGraph V) (n : ℕ)
    (hG : G.CliqueFree 3) (col : V → Fin 3) (hcol : ∀ x y, G.Adj x y → col x ≠ col y)
    (hblocks : disjointBipartiteBound G n) (c : Fin 3) (u : V) :
    let S0 := optSingleNbhdSet G col c u
    let A' := cls col (c + 1) \ S0
    let B' := cls col (c + 2) \ S0
    2 * n ^ 2 + 1 + edgeCountBetween G A' B' + ∑ z ∈ cls col c, reassignGain G S0 A' B' z <
      G.edgeFinset.card :=
  independent_color_move_reassign_bound G n col hcol hblocks c (optSingleNbhdSet G col c u)
    (optSingleNbhdSet_disjoint_cls G col c u) (optSingleNbhdSet_indep G hG col c u)

noncomputable def threshSet {V : Type} [Fintype V] (G : SimpleGraph V) (col : V → Fin 3)
    (c : Fin 3) (m t : ℕ) : Finset V :=
  ((cls col (c + 1)).filter (fun a => t < d2 G col a)) ∪
    ((cls col (c + 2)).filter (fun b => m - t ≤ d1 G col b))

lemma thresh_set_indep {V : Type} [Fintype V] (G : SimpleGraph V) (hG : G.CliqueFree 3)
    (col : V → Fin 3) (hcol : ∀ x y, G.Adj x y → col x ≠ col y)
    (c : Fin 3) (m : ℕ) (hm : (cls col c).card = m) (t : ℕ) :
    ∀ x ∈ threshSet G col c m t, ∀ y ∈ threshSet G col c m t, ¬ G.Adj x y := by
  have hpair : ∀ a ∈ (cls col (c + 1)).filter (fun a => t < d2 G col a),
      ∀ b ∈ (cls col (c + 2)).filter (fun b => m - t ≤ d1 G col b), ¬ G.Adj a b := by
    intro a ha b hb hadj
    have haA := (Finset.mem_filter.1 ha).1
    have hta := (Finset.mem_filter.1 ha).2
    have hbB := (Finset.mem_filter.1 hb).1
    have htb := (Finset.mem_filter.1 hb).2
    have hdisjC : Disjoint ((cls col c).filter (G.Adj a)) ((cls col c).filter (G.Adj b)) := by
      rw [Finset.disjoint_left]
      intro z hza hzb
      exact tri hG hadj (Finset.mem_filter.1 hza).2 (Finset.mem_filter.1 hzb).2
    have hsubC : (cls col c).filter (G.Adj a) ∪ (cls col c).filter (G.Adj b) ⊆ cls col c :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hcard_sum : degIn G (cls col c) a + degIn G (cls col c) b ≤ (cls col c).card := by
      unfold degIn
      rw [← Finset.card_union_of_disjoint hdisjC]
      exact Finset.card_le_card hsubC
    have da : degIn G (cls col c) a = d2 G col a := by
      rw [← (fin3_step c).2.2.1]; exact degIn_cls_eq_d2 G col haA
    have db : degIn G (cls col c) b = d1 G col b := by
      rw [← (fin3_step c).2.1]; exact degIn_cls_eq_d1 G col hbB
    rw [da, db, hm] at hcard_sum
    omega
  intro x hx y hy hadj
  rw [threshSet, Finset.mem_union] at hx hy
  rcases hx with hxA | hxB <;> rcases hy with hyA | hyB
  · exact cls_indep hcol (c + 1) x (Finset.mem_filter.1 hxA).1 y (Finset.mem_filter.1 hyA).1 hadj
  · exact hpair x hxA y hyB hadj
  · exact hpair y hyA x hxB hadj.symm
  · exact cls_indep hcol (c + 2) x (Finset.mem_filter.1 hxB).1 y (Finset.mem_filter.1 hyB).1 hadj

theorem thresh_block_reassign_bound {V : Type} [Fintype V] (G : SimpleGraph V) (n : ℕ)
    (hG : G.CliqueFree 3) (col : V → Fin 3) (hcol : ∀ x y, G.Adj x y → col x ≠ col y)
    (hblocks : disjointBipartiteBound G n) (c : Fin 3) (m : ℕ) (hm : (cls col c).card = m)
    (t : ℕ) :
    let S0 := threshSet G col c m t
    let A' := cls col (c + 1) \ S0
    let B' := cls col (c + 2) \ S0
    2 * n ^ 2 + 1 + edgeCountBetween G A' B' + ∑ z ∈ cls col c, reassignGain G S0 A' B' z <
      G.edgeFinset.card := by
  obtain ⟨hc01, hc02, _⟩ := fin3_distinct c
  have hdisj : Disjoint (threshSet G col c m t) (cls col c) := by
    rw [threshSet, Finset.disjoint_union_left]
    exact ⟨Finset.disjoint_of_subset_left (Finset.filter_subset _ _) (cls_disjoint col hc01.symm),
      Finset.disjoint_of_subset_left (Finset.filter_subset _ _) (cls_disjoint col hc02.symm)⟩
  exact independent_color_move_reassign_bound G n col hcol hblocks c (threshSet G col c m t) hdisj
    (thresh_set_indep G hG col hcol c m hm t)

/-! ## Section 5: Same-color non-edge neighborhood-split two-cut identity -/

noncomputable def scLeft {V : Type} [Fintype V] (G : SimpleGraph V) (u v : V) : Finset V :=
  G.neighborFinset u \ G.neighborFinset v

noncomputable def scRight {V : Type} [Fintype V] (G : SimpleGraph V) (u v : V) : Finset V :=
  G.neighborFinset v \ G.neighborFinset u

noncomputable def scRemA {V : Type} [Fintype V] (G : SimpleGraph V) (col : V → Fin 3)
    (c : Fin 3) (u v : V) : Finset V :=
  cls col (c + 1) \ (scLeft G u v ∪ scRight G u v)

noncomputable def scRemB {V : Type} [Fintype V] (G : SimpleGraph V) (col : V → Fin 3)
    (c : Fin 3) (u v : V) : Finset V :=
  cls col (c + 2) \ (scLeft G u v ∪ scRight G u v)

noncomputable def sameColNonEdgeNS0 {V : Type} [Fintype V] (G : SimpleGraph V) (col : V → Fin 3)
    (c : Fin 3) (u v : V) : ℕ :=
  let P0 := scLeft G u v
  let P1 := scRight G u v
  let P2 := scRemA G col c u v
  let P3 := scRemB G col c u v
  edgeCountBetween G P0 P2 + edgeCountBetween G P1 P3 +
    ∑ z ∈ cls col c, min (degIn G (P0 ∪ P2) z) (degIn G (P1 ∪ P3) z)

noncomputable def sameColNonEdgeNS1 {V : Type} [Fintype V] (G : SimpleGraph V) (col : V → Fin 3)
    (c : Fin 3) (u v : V) : ℕ :=
  let P0 := scLeft G u v
  let P1 := scRight G u v
  let P2 := scRemA G col c u v
  let P3 := scRemB G col c u v
  edgeCountBetween G P0 P3 + edgeCountBetween G P1 P2 +
    ∑ z ∈ cls col c, min (degIn G (P0 ∪ P3) z) (degIn G (P1 ∪ P2) z)

lemma neighborFinset_subset_opp_of_mem_cls {V : Type} [Fintype V] (G : SimpleGraph V)
    (col : V → Fin 3) (hcol : ∀ x y, G.Adj x y → col x ≠ col y) {c : Fin 3} {u : V}
    (hu : u ∈ cls col c) :
    G.neighborFinset u ⊆ cls col (c + 1) ∪ cls col (c + 2) := by
  intro x hx
  have hadj : G.Adj u x := (mem_neighborFinset G u x).1 hx
  have hne : col x ≠ c := by
    rw [← (Finset.mem_filter.1 hu).2]
    exact (hcol u x hadj).symm
  rcases fin3_exhaust c (col x) with h | h | h
  · exact absurd h hne
  · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)

lemma scPart_disjoint_and_indep {V : Type} [Fintype V] (G : SimpleGraph V) (hG : G.CliqueFree 3)
    (col : V → Fin 3) (hcol : ∀ x y, G.Adj x y → col x ≠ col y)
    {c : Fin 3} {u v : V} (hu : u ∈ cls col c) (hv : v ∈ cls col c) :
    let P0 := scLeft G u v
    let P1 := scRight G u v
    let P2 := scRemA G col c u v
    let P3 := scRemB G col c u v
    let P4 := cls col c
    Disjoint P0 P1 ∧ Disjoint P0 P2 ∧ Disjoint P0 P3 ∧ Disjoint P0 P4 ∧
    Disjoint P1 P2 ∧ Disjoint P1 P3 ∧ Disjoint P1 P4 ∧
    Disjoint P2 P3 ∧ Disjoint P2 P4 ∧ Disjoint P3 P4 ∧
    P0 ∪ P1 ∪ P2 ∪ P3 ∪ P4 = univ ∧
    (∀ x ∈ P0, ∀ y ∈ P0, ¬ G.Adj x y) ∧
    (∀ x ∈ P1, ∀ y ∈ P1, ¬ G.Adj x y) ∧
    (∀ x ∈ P2, ∀ y ∈ P2, ¬ G.Adj x y) ∧
    (∀ x ∈ P3, ∀ y ∈ P3, ¬ G.Adj x y) ∧
    (∀ x ∈ P4, ∀ y ∈ P4, ¬ G.Adj x y) := by
  intro P0 P1 P2 P3 P4
  obtain ⟨hc01, hc02, hc12⟩ := fin3_distinct c
  have hsub0 : P0 ⊆ cls col (c + 1) ∪ cls col (c + 2) :=
    Finset.Subset.trans Finset.sdiff_subset (neighborFinset_subset_opp_of_mem_cls G col hcol hu)
  have hsub1 : P1 ⊆ cls col (c + 1) ∪ cls col (c + 2) :=
    Finset.Subset.trans Finset.sdiff_subset (neighborFinset_subset_opp_of_mem_cls G col hcol hv)
  have hdAB_C : Disjoint (cls col (c + 1) ∪ cls col (c + 2)) P4 :=
    Finset.disjoint_union_left.2 ⟨(cls_disjoint col hc01).symm, (cls_disjoint col hc02).symm⟩
  have h01 : Disjoint P0 P1 := by
    rw [Finset.disjoint_left]
    intro x hx0 hx1
    exact (Finset.mem_sdiff.1 hx1).2 (Finset.mem_sdiff.1 hx0).1
  have h02 : Disjoint P0 P2 := by
    rw [Finset.disjoint_left]; intro x hx0 hx2
    exact (Finset.mem_sdiff.1 hx2).2 (Finset.mem_union_left _ hx0)
  have h03 : Disjoint P0 P3 := by
    rw [Finset.disjoint_left]; intro x hx0 hx3
    exact (Finset.mem_sdiff.1 hx3).2 (Finset.mem_union_left _ hx0)
  have h04 : Disjoint P0 P4 := Finset.disjoint_of_subset_left hsub0 hdAB_C
  have h12 : Disjoint P1 P2 := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    exact (Finset.mem_sdiff.1 hx2).2 (Finset.mem_union_right _ hx1)
  have h13 : Disjoint P1 P3 := by
    rw [Finset.disjoint_left]; intro x hx1 hx3
    exact (Finset.mem_sdiff.1 hx3).2 (Finset.mem_union_right _ hx1)
  have h14 : Disjoint P1 P4 := Finset.disjoint_of_subset_left hsub1 hdAB_C
  have h23 : Disjoint P2 P3 :=
    Finset.disjoint_of_subset_left Finset.sdiff_subset (Finset.disjoint_of_subset_right Finset.sdiff_subset (cls_disjoint col hc12))
  have h24 : Disjoint P2 P4 :=
    Finset.disjoint_of_subset_left Finset.sdiff_subset (cls_disjoint col hc01).symm
  have h34 : Disjoint P3 P4 :=
    Finset.disjoint_of_subset_left Finset.sdiff_subset (cls_disjoint col hc02).symm
  have huniv : P0 ∪ P1 ∪ P2 ∪ P3 ∪ P4 = univ := by
    rw [Finset.eq_univ_iff_forall]
    intro x
    simp only [Finset.mem_union, P2, P3, scRemA, scRemB, Finset.mem_sdiff]
    by_cases hx0 : x ∈ P0
    · tauto
    · by_cases hx1 : x ∈ P1
      · tauto
      · rcases fin3_exhaust c (col x) with h | h | h
        · right; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
        · left; left; right
          exact ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, fun hm => by
            rcases hm with h0 | h1; exact hx0 h0; exact hx1 h1⟩
        · left; right
          exact ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, fun hm => by
            rcases hm with h0 | h1; exact hx0 h0; exact hx1 h1⟩
  refine ⟨h01, h02, h03, h04, h12, h13, h14, h23, h24, h34, huniv, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun x hx y hy => neighborFinset_indep G hG u x (Finset.sdiff_subset hx) y (Finset.sdiff_subset hy)
  · exact fun x hx y hy => neighborFinset_indep G hG v x (Finset.sdiff_subset hx) y (Finset.sdiff_subset hy)
  · exact fun x hx y hy => cls_indep hcol (c + 1) x (Finset.sdiff_subset hx) y (Finset.sdiff_subset hy)
  · exact fun x hx y hy => cls_indep hcol (c + 2) x (Finset.sdiff_subset hx) y (Finset.sdiff_subset hy)
  · exact cls_indep hcol c

theorem same_col_nonedge_ns0_bipartite_le {V : Type} [Fintype V] (G : SimpleGraph V)
    (hG : G.CliqueFree 3) (col : V → Fin 3) (hcol : ∀ x y, G.Adj x y → col x ≠ col y)
    {c : Fin 3} {u v : V} (hu : u ∈ cls col c) (hv : v ∈ cls col c) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧
      (G.edgeFinset \ H.edgeFinset).card ≤ sameColNonEdgeNS0 G col c u v := by
  set P0 := scLeft G u v
  set P1 := scRight G u v
  set P2 := scRemA G col c u v
  set P3 := scRemB G col c u v
  set P4 := cls col c
  obtain ⟨h01, h02, h03, h04, h12, h13, h14, h23, h24, h34, huniv, hi0, hi1, hi2, hi3, hi4⟩ :=
    scPart_disjoint_and_indep G hG col hcol hu hv
  have hS01 : Disjoint (P0 ∪ P2) (P1 ∪ P3) :=
    Finset.disjoint_union_left.2
      ⟨Finset.disjoint_union_right.2 ⟨h01, h03⟩, Finset.disjoint_union_right.2 ⟨h12.symm, h23⟩⟩
  have hS0C : Disjoint (P0 ∪ P2) P4 := Finset.disjoint_union_left.2 ⟨h04, h24⟩
  have hS1C : Disjoint (P1 ∪ P3) P4 := Finset.disjoint_union_left.2 ⟨h14, h34⟩
  have huniv' : (P0 ∪ P2) ∪ (P1 ∪ P3) ∪ P4 = univ := by
    rw [← huniv]; ext x; simp only [Finset.mem_union]; tauto
  let S := (P0 ∪ P2) ∪ P4.filter (fun z => degIn G (P0 ∪ P2) z ≤ degIn G (P1 ∪ P3) z)
  obtain ⟨H, hle, hbip, hdiff⟩ := cut_graph G S
  refine ⟨H, hle, hbip, ?_⟩
  rw [hdiff, greedy_cut_card_eq G (P0 ∪ P2) (P1 ∪ P3) P4 hS01 hS0C hS1C huniv' hi4,
    ← edgeCountBetween_eq_filter_union G P0 P2 h02 hi0 hi2,
    ← edgeCountBetween_eq_filter_union G P1 P3 h13 hi1 hi3]
  exact le_rfl

theorem same_col_nonedge_ns1_bipartite_le {V : Type} [Fintype V] (G : SimpleGraph V)
    (hG : G.CliqueFree 3) (col : V → Fin 3) (hcol : ∀ x y, G.Adj x y → col x ≠ col y)
    {c : Fin 3} {u v : V} (hu : u ∈ cls col c) (hv : v ∈ cls col c) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧
      (G.edgeFinset \ H.edgeFinset).card ≤ sameColNonEdgeNS1 G col c u v := by
  set P0 := scLeft G u v
  set P1 := scRight G u v
  set P2 := scRemA G col c u v
  set P3 := scRemB G col c u v
  set P4 := cls col c
  obtain ⟨h01, h02, h03, h04, h12, h13, h14, h23, h24, h34, huniv, hi0, hi1, hi2, hi3, hi4⟩ :=
    scPart_disjoint_and_indep G hG col hcol hu hv
  have hS01 : Disjoint (P0 ∪ P3) (P1 ∪ P2) :=
    Finset.disjoint_union_left.2
      ⟨Finset.disjoint_union_right.2 ⟨h01, h02⟩, Finset.disjoint_union_right.2 ⟨h13.symm, h23.symm⟩⟩
  have hS0C : Disjoint (P0 ∪ P3) P4 := Finset.disjoint_union_left.2 ⟨h04, h34⟩
  have hS1C : Disjoint (P1 ∪ P2) P4 := Finset.disjoint_union_left.2 ⟨h14, h24⟩
  have huniv' : (P0 ∪ P3) ∪ (P1 ∪ P2) ∪ P4 = univ := by
    rw [← huniv]; ext x; simp only [Finset.mem_union]; tauto
  let S := (P0 ∪ P3) ∪ P4.filter (fun z => degIn G (P0 ∪ P3) z ≤ degIn G (P1 ∪ P2) z)
  obtain ⟨H, hle, hbip, hdiff⟩ := cut_graph G S
  refine ⟨H, hle, hbip, ?_⟩
  rw [hdiff, greedy_cut_card_eq G (P0 ∪ P3) (P1 ∪ P2) P4 hS01 hS0C hS1C huniv' hi4,
    ← edgeCountBetween_eq_filter_union G P0 P3 h03 hi0 hi3,
    ← edgeCountBetween_eq_filter_union G P1 P2 h12 hi1 hi2]
  exact le_rfl

lemma min_two_cut_four_int (a b c d : ℤ) :
    min (a + c) (b + d) + min (a + d) (b + c) + max |a - b| |c - d| = a + b + c + d := by
  rcases le_total (a + c) (b + d) with h1 | h1 <;>
    rcases le_total (a + d) (b + c) with h2 | h2 <;>
    rcases le_total a b with h3 | h3 <;>
    rcases le_total c d with h4 | h4 <;>
    simp only [min_eq_left, min_eq_right, max_def, *]
  all_goals
    try rw [abs_of_nonneg (by omega : 0 ≤ a - b)]
    try rw [abs_of_nonpos (by omega : a - b ≤ 0)]
    try rw [abs_of_nonneg (by omega : 0 ≤ c - d)]
    try rw [abs_of_nonpos (by omega : c - d ≤ 0)]
    split_ifs <;> omega

lemma min_two_cut_four_nat (a b c d : ℕ) :
    min (a + c) (b + d) + min (a + d) (b + c) +
      max (Int.natAbs ((a : ℤ) - b)) (Int.natAbs ((c : ℤ) - d)) =
      a + b + c + d := by
  have h := min_two_cut_four_int (a : ℤ) (b : ℤ) (c : ℤ) (d : ℤ)
  zify
  simpa [Int.natCast_natAbs] using h

theorem same_col_nonedge_ns_two_cut_eq {V : Type} [Fintype V] (G : SimpleGraph V)
    (hG : G.CliqueFree 3) (col : V → Fin 3) (hcol : ∀ x y, G.Adj x y → col x ≠ col y)
    {c : Fin 3} {u v : V} (hu : u ∈ cls col c) (hv : v ∈ cls col c) :
    sameColNonEdgeNS0 G col c u v + sameColNonEdgeNS1 G col c u v +
      edgeCountBetween G (scLeft G u v) (scRight G u v) +
      edgeCountBetween G (scRemA G col c u v) (scRemB G col c u v) +
      ∑ z ∈ cls col c,
        max (Int.natAbs ((degIn G (scLeft G u v) z : ℤ) - degIn G (scRight G u v) z))
            (Int.natAbs ((degIn G (scRemA G col c u v) z : ℤ) - degIn G (scRemB G col c u v) z)) =
      G.edgeFinset.card := by
  set P0 := scLeft G u v
  set P1 := scRight G u v
  set P2 := scRemA G col c u v
  set P3 := scRemB G col c u v
  set P4 := cls col c
  obtain ⟨h01, h02, h03, h04, h12, h13, h14, h23, h24, h34, huniv, hi0, hi1, hi2, hi3, hi4⟩ :=
    scPart_disjoint_and_indep G hG col hcol hu hv
  have hE := edgeFinset_card_five_part G P0 P1 P2 P3 P4
    h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 huniv hi0 hi1 hi2 hi3 hi4
  have hsum_deg : ∑ z ∈ P4, (degIn G P0 z + degIn G P1 z + degIn G P2 z + degIn G P3 z) =
      edgeCountBetween G P0 P4 + edgeCountBetween G P1 P4 +
        edgeCountBetween G P2 P4 + edgeCountBetween G P3 P4 := by
    simp only [Finset.sum_add_distrib, ← edgeCountBetween_eq_sum_degIn_right]
  have hpt : ∀ z ∈ P4,
      min (degIn G (P0 ∪ P2) z) (degIn G (P1 ∪ P3) z) +
        min (degIn G (P0 ∪ P3) z) (degIn G (P1 ∪ P2) z) +
        max (Int.natAbs ((degIn G P0 z : ℤ) - degIn G P1 z))
            (Int.natAbs ((degIn G P2 z : ℤ) - degIn G P3 z)) =
        degIn G P0 z + degIn G P1 z + degIn G P2 z + degIn G P3 z := by
    intro z _
    rw [degIn_union G P0 P2 h02 z, degIn_union G P1 P3 h13 z,
      degIn_union G P0 P3 h03 z, degIn_union G P1 P2 h12 z]
    exact min_two_cut_four_nat (degIn G P0 z) (degIn G P1 z) (degIn G P2 z) (degIn G P3 z)
  have hsum_min := Finset.sum_congr rfl hpt
  simp only [Finset.sum_add_distrib] at hsum_deg hsum_min
  rw [hsum_deg] at hsum_min
  have h01' : edgeCountBetween G P0 P2 + edgeCountBetween G P1 P3 +
      ∑ z ∈ P4, min (degIn G (P0 ∪ P2) z) (degIn G (P1 ∪ P3) z) =
      sameColNonEdgeNS0 G col c u v := rfl
  have h02' : edgeCountBetween G P0 P3 + edgeCountBetween G P1 P2 +
      ∑ z ∈ P4, min (degIn G (P0 ∪ P3) z) (degIn G (P1 ∪ P2) z) =
      sameColNonEdgeNS1 G col c u v := rfl
  change sameColNonEdgeNS0 G col c u v + sameColNonEdgeNS1 G col c u v +
      edgeCountBetween G P0 P1 + edgeCountBetween G P2 P3 +
      ∑ z ∈ P4,
        max (Int.natAbs ((degIn G P0 z : ℤ) - degIn G P1 z))
            (Int.natAbs ((degIn G P2 z : ℤ) - degIn G P3 z)) = G.edgeFinset.card
  rw [← h01', ← h02']
  omega


/-- Charging the change in a target's common-neighbor count to the two
    orientations of a same-color pair cut. -/
theorem same_color_pair_min_add_overlap_le {V : Type} [Fintype V]
    (G : SimpleGraph V) (hG : G.CliqueFree 3) (col : V → Fin 3)
    (hcol : ∀ x y, G.Adj x y → col x ≠ col y) {c : Fin 3} {u v : V}
    (hu : u ∈ cls col c) (hv : v ∈ cls col c) :
    2 * min (sameColNonEdgeNS0 G col c u v) (sameColNonEdgeNS1 G col c u v) +
      edgeCountBetween G (scLeft G u v) (scRight G u v) +
      edgeCountBetween G (scRemA G col c u v) (scRemB G col c u v) +
      (∑ z ∈ cls col c, Int.natAbs ((degIn G (G.neighborFinset u) z : ℤ) -
        degIn G (G.neighborFinset v) z)) ≤ G.edgeFinset.card := by
  have split_degree (S T : Finset V) (z : V) :
      degIn G (S \ T) z + degIn G (S ∩ T) z = degIn G S z := by
    rw [← degIn_union G _ _ (Finset.disjoint_sdiff_inter S T), Finset.sdiff_union_inter]
  have change_overlap (z : V) :
      (degIn G (G.neighborFinset u) z : ℤ) - degIn G (G.neighborFinset v) z =
      (degIn G (scLeft G u v) z : ℤ) - degIn G (scRight G u v) z := by
    have h₁ := split_degree (G.neighborFinset u) (G.neighborFinset v) z
    have h₂ := split_degree (G.neighborFinset v) (G.neighborFinset u) z
    rw [Finset.inter_comm] at h₂
    unfold scLeft scRight
    omega
  rw [← same_col_nonedge_ns_two_cut_eq G hG col hcol hu hv]
  apply Nat.add_le_add
  · apply Nat.add_le_add_right
    apply Nat.add_le_add_right
    omega
  · apply Finset.sum_le_sum
    intro z _
    rw [change_overlap]
    exact le_max_left _ _

end
end
end Erdos23ThreeColOptHalfNS


namespace Erdos23ThreeColSD
section

open SimpleGraph Finset

lemma fin3_distinct : ∀ i : Fin 3, i ≠ i + 1 ∧ i ≠ i + 2 ∧ i + 1 ≠ i + 2 := by decide +kernel
lemma fin3_exhaust : ∀ i x : Fin 3, x = i ∨ x = i + 1 ∨ x = i + 2 := by decide +kernel
lemma fin3_cases : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide +kernel
lemma fin5_cases : ∀ x : Fin 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by decide +kernel
lemma fin3_zero_add1 : (0 : Fin 3) + 1 = 1 := by decide +kernel
lemma fin3_zero_add2 : (0 : Fin 3) + 2 = 2 := by decide +kernel
lemma fin3_one_add1 : (1 : Fin 3) + 1 = 2 := by decide +kernel
lemma fin3_one_add2 : (1 : Fin 3) + 2 = 0 := by decide +kernel
lemma fin3_two_add1 : (2 : Fin 3) + 1 = 0 := by decide +kernel
lemma fin3_two_add2 : (2 : Fin 3) + 2 = 1 := by decide +kernel

section
open scoped Classical

/-- The two-disjoint-induced-bipartite-blocks hypothesis from Leaf 3 (`H1`). -/
def disjointBipartiteBound {V : Type} [Fintype V] (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∀ W₁ W₂ : Finset V, Disjoint W₁ W₂ → ∀ b₁ b₂ : V → Bool,
    (∀ x ∈ W₁, ∀ y ∈ W₁, G.Adj x y → b₁ x ≠ b₁ y) →
    (∀ x ∈ W₂, ∀ y ∈ W₂, G.Adj x y → b₂ x ≠ b₂ y) →
    2 * n ^ 2 + 1 + (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ W₁)).card +
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ W₂)).card < G.edgeFinset.card

noncomputable def cls {V : Type} [Fintype V] (col : V → Fin 3) (i : Fin 3) : Finset V :=
  univ.filter (fun v => col v = i)

noncomputable def edgeCountBetween {V : Type} [Fintype V] (G : SimpleGraph V)
    (S T : Finset V) : ℕ :=
  ((S ×ˢ T).filter (fun p => G.Adj p.1 p.2)).card

noncomputable def degIn {V : Type} [Fintype V] (G : SimpleGraph V)
    (S : Finset V) (x : V) : ℕ :=
  (S.filter (G.Adj x)).card

noncomputable def sdLeft {V : Type} [Fintype V] (G : SimpleGraph V) (u v : V) : Finset V :=
  G.neighborFinset u \ G.neighborFinset v

noncomputable def sdRight {V : Type} [Fintype V] (G : SimpleGraph V) (u v : V) : Finset V :=
  G.neighborFinset v \ G.neighborFinset u

noncomputable def sdRem {V : Type} [Fintype V] (G : SimpleGraph V) (u v : V) : Finset V :=
  univ \ (sdLeft G u v ∪ sdRight G u v)

noncomputable def sdAttachGain {V : Type} [Fintype V] (G : SimpleGraph V) (col : V → Fin 3)
    (u v : V) (c : Fin 3) (z : V) (j : Fin 5) : ℕ :=
  if j = 0 then degIn G (sdRight G u v) z
  else if j = 1 then degIn G (sdLeft G u v) z
  else if j = 2 then degIn G (sdRem G u v ∩ cls col (c + 2)) z
  else if j = 3 then degIn G (sdRem G u v ∩ cls col (c + 1)) z
  else 0

noncomputable def sdLegal {V : Type} [Fintype V] (G : SimpleGraph V) (col : V → Fin 3)
    (u v : V) (c : Fin 3) (z : V) (j : Fin 5) : Prop :=
  if j = 0 then ∀ x ∈ sdLeft G u v, ¬ G.Adj z x
  else if j = 1 then ∀ x ∈ sdRight G u v, ¬ G.Adj z x
  else if j = 2 then ∀ x ∈ sdRem G u v ∩ cls col (c + 1), ¬ G.Adj z x
  else if j = 3 then ∀ x ∈ sdRem G u v ∩ cls col (c + 2), ¬ G.Adj z x
  else True

noncomputable def sdOptGain {V : Type} [Fintype V] (G : SimpleGraph V) (col : V → Fin 3)
    (u v : V) (c : Fin 3) (z : V) (j : Fin 5) : ℕ :=
  if sdLegal G col u v c z j then sdAttachGain G col u v c z j else 0

noncomputable def sdGreedyGain {V : Type} [Fintype V] (G : SimpleGraph V) (col : V → Fin 3)
    (u v : V) (c : Fin 3) (z : V) : ℕ :=
  max (sdOptGain G col u v c z 0)
    (max (sdOptGain G col u v c z 1)
      (max (sdOptGain G col u v c z 2) (sdOptGain G col u v c z 3)))

noncomputable def singleNbhdScore {V : Type} [Fintype V] (G : SimpleGraph V)
    (col : V → Fin 3) (u : V) : ℕ :=
  edgeCountBetween G (G.neighborFinset u) (cls col (col u)) +
  edgeCountBetween G (cls col (col u + 1) \ G.neighborFinset u)
    (cls col (col u + 2) \ G.neighborFinset u)

private lemma tri {V : Type} {G : SimpleGraph V} (hG : G.CliqueFree 3) {a b c : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) : False :=
  hG {a, b, c} (is3Clique_triple_iff.2 ⟨hab, hac, hbc⟩)

private lemma two_mul_sq_add_sub_sq_ge (m s : ℕ) (hs : s ≤ m) :
    m ^ 2 ≤ 2 * (s ^ 2 + (m - s) ^ 2) := by
  have hm : (s : ℤ) ≤ m := Int.ofNat_le.mpr hs
  have hsq : 0 ≤ (2 * (s : ℤ) - m) * (2 * (s : ℤ) - m) := mul_self_nonneg _
  have hid : 2 * ((s : ℤ) ^ 2 + ((m : ℤ) - s) ^ 2) - (m : ℤ) ^ 2 =
      (2 * (s : ℤ) - m) * (2 * (s : ℤ) - m) := by ring
  have hcast : ((m - s : ℕ) : ℤ) = (m : ℤ) - s := Int.ofNat_sub hs
  have hineq : (m : ℤ) ^ 2 ≤ 2 * ((s : ℤ) ^ 2 + ((m - s : ℕ) : ℤ) ^ 2) := by
    rw [hcast]
    linarith
  exact_mod_cast hineq

private lemma cls_disjoint {V : Type} [Fintype V] (col : V → Fin 3) {i j : Fin 3} (hij : i ≠ j) :
    Disjoint (cls col i) (cls col j) :=
  Finset.disjoint_filter.2 fun _ _ hi hj => hij (hi.symm.trans hj)

private lemma cls_indep {V : Type} [Fintype V] (G : SimpleGraph V) (col : V → Fin 3)
    (hcol : ∀ x y, G.Adj x y → col x ≠ col y) (i : Fin 3) :
    ∀ x ∈ cls col i, ∀ y ∈ cls col i, ¬ G.Adj x y := by
  intro x hx y hy hxy
  have hcx : col x = i := (Finset.mem_filter.1 hx).2
  have hcy : col y = i := (Finset.mem_filter.1 hy).2
  exact hcol x y hxy (hcx.trans hcy.symm)

private lemma neighborFinset_indep {V : Type} [Fintype V] (G : SimpleGraph V)
    (hG : G.CliqueFree 3) (u : V) :
    ∀ x ∈ G.neighborFinset u, ∀ y ∈ G.neighborFinset u, ¬ G.Adj x y := by
  intro x hx y hy hxy
  exact tri hG ((mem_neighborFinset _ _ _).1 hx) ((mem_neighborFinset _ _ _).1 hy) hxy

private lemma edgeCountBetween_comm {V : Type} [Fintype V] (G : SimpleGraph V) (S T : Finset V) :
    edgeCountBetween G S T = edgeCountBetween G T S := by
  dsimp only [edgeCountBetween]
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
  · intro p1 _ p2 _ h
    cases p1; cases p2; simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩
  · intro q hq
    rw [Finset.mem_filter, Finset.mem_product] at hq
    exact ⟨(q.2, q.1), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hq.1.2, hq.1.1⟩, hq.2.symm⟩, rfl⟩

private lemma edgeCountBetween_union_left {V : Type} [Fintype V] (G : SimpleGraph V)
    (S1 S2 T : Finset V) (hdisj : Disjoint S1 S2) :
    edgeCountBetween G (S1 ∪ S2) T = edgeCountBetween G S1 T + edgeCountBetween G S2 T := by
  dsimp only [edgeCountBetween]
  have hun : ((S1 ∪ S2) ×ˢ T).filter (fun p => G.Adj p.1 p.2) =
      (S1 ×ˢ T).filter (fun p => G.Adj p.1 p.2) ∪
      (S2 ×ˢ T).filter (fun p => G.Adj p.1 p.2) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union]; tauto
  have hdj : Disjoint ((S1 ×ˢ T).filter (fun p => G.Adj p.1 p.2))
      ((S2 ×ˢ T).filter (fun p => G.Adj p.1 p.2)) := by
    refine Finset.disjoint_left.2 fun p hp1 hp2 => ?_
    rw [Finset.mem_filter, Finset.mem_product] at hp1 hp2
    exact Finset.disjoint_left.1 hdisj hp1.1.1 hp2.1.1
  rw [hun, Finset.card_union_of_disjoint hdj]

private lemma edgeCountBetween_union_right {V : Type} [Fintype V] (G : SimpleGraph V)
    (S T1 T2 : Finset V) (hdisj : Disjoint T1 T2) :
    edgeCountBetween G S (T1 ∪ T2) = edgeCountBetween G S T1 + edgeCountBetween G S T2 := by
  rw [edgeCountBetween_comm G S (T1 ∪ T2), edgeCountBetween_union_left G T1 T2 S hdisj,
    edgeCountBetween_comm G T1 S, edgeCountBetween_comm G T2 S]

private lemma edgeCountBetween_zero_of_indep {V : Type} [Fintype V] (G : SimpleGraph V)
    (S T : Finset V) (h : ∀ x ∈ S, ∀ y ∈ T, ¬ G.Adj x y) :
    edgeCountBetween G S T = 0 := by
  dsimp only [edgeCountBetween]
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp
  rw [Finset.mem_product] at hp
  exact h p.1 hp.1 p.2 hp.2

private lemma edgeCountBetween_eq_sum_degIn_left {V : Type} [Fintype V] (G : SimpleGraph V)
    (S T : Finset V) :
    edgeCountBetween G S T = ∑ x ∈ S, degIn G T x := by
  dsimp only [edgeCountBetween, degIn]
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.card_filter]

private lemma edgeCountBetween_eq_sum_degIn_right {V : Type} [Fintype V] (G : SimpleGraph V)
    (S T : Finset V) :
    edgeCountBetween G S T = ∑ y ∈ T, degIn G S y := by
  rw [edgeCountBetween_comm, edgeCountBetween_eq_sum_degIn_left]

private lemma edgeCountBetween_eq_filter_union {V : Type} [Fintype V] (G : SimpleGraph V)
    (S0 S1 : Finset V) (h01 : Disjoint S0 S1)
    (hi0 : ∀ x ∈ S0, ∀ y ∈ S0, ¬ G.Adj x y)
    (hi1 : ∀ x ∈ S1, ∀ y ∈ S1, ¬ G.Adj x y) :
    edgeCountBetween G S0 S1 =
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ S0 ∪ S1)).card := by
  dsimp only [edgeCountBetween]
  refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_product] at hp
    refine Finset.mem_filter.2 ⟨?_, ?_⟩
    · rw [mem_edgeFinset, mem_edgeSet]; exact hp.2
    · intro x hx
      rcases Sym2.mem_iff.1 hx with rfl | rfl
      · exact Finset.mem_union_left _ hp.1.1
      · exact Finset.mem_union_right _ hp.1.2
  · intro p1 hp1 p2 hp2 heq
    rw [Finset.mem_filter, Finset.mem_product] at hp1 hp2
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exfalso
      have hx : p1.1 ∈ S1 := h1 ▸ hp2.1.2
      exact Finset.disjoint_left.1 h01 hp1.1.1 hx
  · intro e he
    induction e using Sym2.ind with
    | h a b =>
      rw [Finset.mem_filter, mem_edgeFinset, mem_edgeSet] at he
      have hadj : G.Adj a b := he.1
      have ha : a ∈ S0 ∪ S1 := he.2 a (Sym2.mem_mk_left a b)
      have hb : b ∈ S0 ∪ S1 := he.2 b (Sym2.mem_mk_right a b)
      rcases Finset.mem_union.1 ha with ha0 | ha1 <;>
        rcases Finset.mem_union.1 hb with hb0 | hb1
      · exact (hi0 a ha0 b hb0 hadj).elim
      · exact ⟨(a, b), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ha0, hb1⟩, hadj⟩, rfl⟩
      · exact ⟨(b, a), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hb0, ha1⟩, hadj.symm⟩,
          Sym2.eq_swap⟩
      · exact (hi1 a ha1 b hb1 hadj).elim

/-- Any four pairwise disjoint independent sets yield an upper bound via `disjointBipartiteBound`. -/
lemma disjoint_bipartite_four_sides {V : Type} [Fintype V] (G : SimpleGraph V) (n : ℕ)
    (hblocks : disjointBipartiteBound G n)
    (S0 S1 S2 S3 : Finset V)
    (h01 : Disjoint S0 S1) (h23 : Disjoint S2 S3)
    (hd : Disjoint (S0 ∪ S1) (S2 ∪ S3))
    (hi0 : ∀ x ∈ S0, ∀ y ∈ S0, ¬ G.Adj x y)
    (hi1 : ∀ x ∈ S1, ∀ y ∈ S1, ¬ G.Adj x y)
    (hi2 : ∀ x ∈ S2, ∀ y ∈ S2, ¬ G.Adj x y)
    (hi3 : ∀ x ∈ S3, ∀ y ∈ S3, ¬ G.Adj x y) :
    2 * n ^ 2 + 1 + edgeCountBetween G S0 S1 + edgeCountBetween G S2 S3 <
      G.edgeFinset.card := by
  let b1 : V → Bool := fun x => decide (x ∈ S0)
  let b2 : V → Bool := fun x => decide (x ∈ S2)
  have hb1 : ∀ x ∈ S0 ∪ S1, ∀ y ∈ S0 ∪ S1, G.Adj x y → b1 x ≠ b1 y := by
    intro x hx y hy hxy
    rcases Finset.mem_union.1 hx with hx0 | hx1 <;>
      rcases Finset.mem_union.1 hy with hy0 | hy1
    · exact (hi0 x hx0 y hy0 hxy).elim
    · have hy0 : y ∉ S0 := fun h => Finset.disjoint_left.1 h01 h hy1
      simp [b1, hx0, hy0]
    · have hx0 : x ∉ S0 := fun h => Finset.disjoint_left.1 h01 h hx1
      simp [b1, hx0, hy0]
    · exact (hi1 x hx1 y hy1 hxy).elim
  have hb2 : ∀ x ∈ S2 ∪ S3, ∀ y ∈ S2 ∪ S3, G.Adj x y → b2 x ≠ b2 y := by
    intro x hx y hy hxy
    rcases Finset.mem_union.1 hx with hx2 | hx3 <;>
      rcases Finset.mem_union.1 hy with hy2 | hy3
    · exact (hi2 x hx2 y hy2 hxy).elim
    · have hy2 : y ∉ S2 := fun h => Finset.disjoint_left.1 h23 h hy3
      simp [b2, hx2, hy2]
    · have hx2 : x ∉ S2 := fun h => Finset.disjoint_left.1 h23 h hx3
      simp [b2, hx2, hy2]
    · exact (hi3 x hx3 y hy3 hxy).elim
  have hmain := hblocks (S0 ∪ S1) (S2 ∪ S3) hd b1 b2 hb1 hb2
  rw [← edgeCountBetween_eq_filter_union G S0 S1 h01 hi0 hi1,
      ← edgeCountBetween_eq_filter_union G S2 S3 h23 hi2 hi3] at hmain
  exact hmain

/-- For any valid attachment assignment `f : V → Fin 5` on `sdRem G u v ∩ cls col c`,
    the symmetric-difference two-starting-point construction satisfies `disjointBipartiteBound`. -/
theorem sd_blocks_bound {V : Type} [Fintype V] (G : SimpleGraph V) (n : ℕ)
    (hG : G.CliqueFree 3) (col : V → Fin 3) (hcol : ∀ x y, G.Adj x y → col x ≠ col y)
    (hblocks : disjointBipartiteBound G n) (u v : V) (c : Fin 3)
    (f : V → Fin 5)
    (hf : ∀ z ∈ sdRem G u v ∩ cls col c, sdLegal G col u v c z (f z)) :
    2 * n ^ 2 + 1 +
      edgeCountBetween G (sdLeft G u v) (sdRight G u v) +
      edgeCountBetween G (sdRem G u v ∩ cls col (c + 1)) (sdRem G u v ∩ cls col (c + 2)) +
      ∑ z ∈ sdRem G u v ∩ cls col c, sdAttachGain G col u v c z (f z) <
      G.edgeFinset.card := by
  set L := sdLeft G u v
  set R := sdRight G u v
  set U := sdRem G u v
  set A' := U ∩ cls col (c + 1)
  set B' := U ∩ cls col (c + 2)
  set C' := U ∩ cls col c
  set C0 := C'.filter (fun z => f z = 0)
  set C1 := C'.filter (fun z => f z = 1)
  set C2 := C'.filter (fun z => f z = 2)
  set C3 := C'.filter (fun z => f z = 3)
  set C4 := C'.filter (fun z => f z = 4)
  set S0 := L ∪ C0
  set S1 := R ∪ C1
  set S2 := A' ∪ C2
  set S3 := B' ∪ C3
  have hLR : Disjoint L R := by
    refine Finset.disjoint_left.2 fun x hxL hxR => ?_
    exact (Finset.mem_sdiff.1 hxR).2 (Finset.mem_sdiff.1 hxL).1
  have hLU : Disjoint L U := by
    refine Finset.disjoint_left.2 fun x hxL hxU => ?_
    exact (Finset.mem_sdiff.1 hxU).2 (Finset.mem_union_left _ hxL)
  have hRU : Disjoint R U := by
    refine Finset.disjoint_left.2 fun x hxR hxU => ?_
    exact (Finset.mem_sdiff.1 hxU).2 (Finset.mem_union_right _ hxR)
  have hLA' : Disjoint L A' := Finset.disjoint_of_subset_right Finset.inter_subset_left hLU
  have hLB' : Disjoint L B' := Finset.disjoint_of_subset_right Finset.inter_subset_left hLU
  have hLC' : Disjoint L C' := Finset.disjoint_of_subset_right Finset.inter_subset_left hLU
  have hRA' : Disjoint R A' := Finset.disjoint_of_subset_right Finset.inter_subset_left hRU
  have hRB' : Disjoint R B' := Finset.disjoint_of_subset_right Finset.inter_subset_left hRU
  have hRC' : Disjoint R C' := Finset.disjoint_of_subset_right Finset.inter_subset_left hRU
  obtain ⟨hc01, hc02, hc12⟩ := fin3_distinct c
  have hA'B' : Disjoint A' B' :=
    Finset.disjoint_of_subset_left Finset.inter_subset_right
      (Finset.disjoint_of_subset_right Finset.inter_subset_right (cls_disjoint col hc12))
  have hA'C' : Disjoint A' C' :=
    Finset.disjoint_of_subset_left Finset.inter_subset_right
      (Finset.disjoint_of_subset_right Finset.inter_subset_right (cls_disjoint col hc01.symm))
  have hB'C' : Disjoint B' C' :=
    Finset.disjoint_of_subset_left Finset.inter_subset_right
      (Finset.disjoint_of_subset_right Finset.inter_subset_right (cls_disjoint col hc02.symm))
  have hCjk : ∀ {j k : Fin 5}, j ≠ k →
      Disjoint (C'.filter (fun z => f z = j)) (C'.filter (fun z => f z = k)) := by
    intro j k hjk
    exact Finset.disjoint_filter.2 fun z _ hzj hzk => hjk (hzj.symm.trans hzk)
  have h01 : Disjoint S0 S1 := by
    refine Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_right.2 ⟨hLR, ?_⟩, ?_⟩
    · exact Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hLC'
    · refine Finset.disjoint_union_right.2 ⟨?_, hCjk (by decide)⟩
      exact Finset.disjoint_of_subset_left (Finset.filter_subset _ _) hRC'.symm
  have h23 : Disjoint S2 S3 := by
    refine Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_right.2 ⟨hA'B', ?_⟩, ?_⟩
    · exact Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hA'C'
    · refine Finset.disjoint_union_right.2 ⟨?_, hCjk (by decide)⟩
      exact Finset.disjoint_of_subset_left (Finset.filter_subset _ _) hB'C'.symm
  have hd : Disjoint (S0 ∪ S1) (S2 ∪ S3) := by
    have hL23 : Disjoint L (S2 ∪ S3) := by
      refine Finset.disjoint_union_right.2 ⟨Finset.disjoint_union_right.2 ⟨hLA', ?_⟩, ?_⟩
      · exact Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hLC'
      · exact Finset.disjoint_union_right.2 ⟨hLB', Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hLC'⟩
    have hR23 : Disjoint R (S2 ∪ S3) := by
      refine Finset.disjoint_union_right.2 ⟨Finset.disjoint_union_right.2 ⟨hRA', ?_⟩, ?_⟩
      · exact Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hRC'
      · exact Finset.disjoint_union_right.2 ⟨hRB', Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hRC'⟩
    have hC023 : Disjoint C0 (S2 ∪ S3) := by
      refine Finset.disjoint_union_right.2 ⟨Finset.disjoint_union_right.2 ⟨?_, hCjk (by decide)⟩, ?_⟩
      · exact Finset.disjoint_of_subset_left (Finset.filter_subset _ _) hA'C'.symm
      · refine Finset.disjoint_union_right.2 ⟨?_, hCjk (by decide)⟩
        exact Finset.disjoint_of_subset_left (Finset.filter_subset _ _) hB'C'.symm
    have hC123 : Disjoint C1 (S2 ∪ S3) := by
      refine Finset.disjoint_union_right.2 ⟨Finset.disjoint_union_right.2 ⟨?_, hCjk (by decide)⟩, ?_⟩
      · exact Finset.disjoint_of_subset_left (Finset.filter_subset _ _) hA'C'.symm
      · refine Finset.disjoint_union_right.2 ⟨?_, hCjk (by decide)⟩
        exact Finset.disjoint_of_subset_left (Finset.filter_subset _ _) hB'C'.symm
    exact Finset.disjoint_union_left.2
      ⟨Finset.disjoint_union_left.2 ⟨hL23, hC023⟩, Finset.disjoint_union_left.2 ⟨hR23, hC123⟩⟩
  have hLi : ∀ x ∈ L, ∀ y ∈ L, ¬ G.Adj x y := fun x hx y hy =>
    neighborFinset_indep G hG u x (Finset.mem_sdiff.1 hx).1 y (Finset.mem_sdiff.1 hy).1
  have hRi : ∀ x ∈ R, ∀ y ∈ R, ¬ G.Adj x y := fun x hx y hy =>
    neighborFinset_indep G hG v x (Finset.mem_sdiff.1 hx).1 y (Finset.mem_sdiff.1 hy).1
  have hA'i : ∀ x ∈ A', ∀ y ∈ A', ¬ G.Adj x y := fun x hx y hy =>
    cls_indep G col hcol (c + 1) x (Finset.mem_inter.1 hx).2 y (Finset.mem_inter.1 hy).2
  have hB'i : ∀ x ∈ B', ∀ y ∈ B', ¬ G.Adj x y := fun x hx y hy =>
    cls_indep G col hcol (c + 2) x (Finset.mem_inter.1 hx).2 y (Finset.mem_inter.1 hy).2
  have hC'i : ∀ x ∈ C', ∀ y ∈ C', ¬ G.Adj x y := fun x hx y hy =>
    cls_indep G col hcol c x (Finset.mem_inter.1 hx).2 y (Finset.mem_inter.1 hy).2
  have hi0 : ∀ x ∈ S0, ∀ y ∈ S0, ¬ G.Adj x y := by
    intro x hx y hy hxy
    rcases Finset.mem_union.1 hx with hxL | hx0 <;>
      rcases Finset.mem_union.1 hy with hyL | hy0
    · exact hLi x hxL y hyL hxy
    · have hy' := Finset.mem_filter.1 hy0
      have hleg := hf y hy'.1
      rw [hy'.2] at hleg
      exact hleg x hxL hxy.symm
    · have hx' := Finset.mem_filter.1 hx0
      have hleg := hf x hx'.1
      rw [hx'.2] at hleg
      exact hleg y hyL hxy
    · exact hC'i x (Finset.mem_filter.1 hx0).1 y (Finset.mem_filter.1 hy0).1 hxy
  have hi1 : ∀ x ∈ S1, ∀ y ∈ S1, ¬ G.Adj x y := by
    intro x hx y hy hxy
    rcases Finset.mem_union.1 hx with hxR | hx1 <;>
      rcases Finset.mem_union.1 hy with hyR | hy1
    · exact hRi x hxR y hyR hxy
    · have hy' := Finset.mem_filter.1 hy1
      have hleg := hf y hy'.1
      rw [hy'.2] at hleg
      exact hleg x hxR hxy.symm
    · have hx' := Finset.mem_filter.1 hx1
      have hleg := hf x hx'.1
      rw [hx'.2] at hleg
      exact hleg y hyR hxy
    · exact hC'i x (Finset.mem_filter.1 hx1).1 y (Finset.mem_filter.1 hy1).1 hxy
  have hi2 : ∀ x ∈ S2, ∀ y ∈ S2, ¬ G.Adj x y := by
    intro x hx y hy hxy
    rcases Finset.mem_union.1 hx with hxA | hx2 <;>
      rcases Finset.mem_union.1 hy with hyA | hy2
    · exact hA'i x hxA y hyA hxy
    · have hy' := Finset.mem_filter.1 hy2
      have hleg := hf y hy'.1
      rw [hy'.2] at hleg
      exact hleg x hxA hxy.symm
    · have hx' := Finset.mem_filter.1 hx2
      have hleg := hf x hx'.1
      rw [hx'.2] at hleg
      exact hleg y hyA hxy
    · exact hC'i x (Finset.mem_filter.1 hx2).1 y (Finset.mem_filter.1 hy2).1 hxy
  have hi3 : ∀ x ∈ S3, ∀ y ∈ S3, ¬ G.Adj x y := by
    intro x hx y hy hxy
    rcases Finset.mem_union.1 hx with hxB | hx3 <;>
      rcases Finset.mem_union.1 hy with hyB | hy3
    · exact hB'i x hxB y hyB hxy
    · have hy' := Finset.mem_filter.1 hy3
      have hleg := hf y hy'.1
      rw [hy'.2] at hleg
      exact hleg x hxB hxy.symm
    · have hx' := Finset.mem_filter.1 hx3
      have hleg := hf x hx'.1
      rw [hx'.2] at hleg
      exact hleg y hyB hxy
    · exact hC'i x (Finset.mem_filter.1 hx3).1 y (Finset.mem_filter.1 hy3).1 hxy
  have hbound := disjoint_bipartite_four_sides G n hblocks S0 S1 S2 S3 h01 h23 hd hi0 hi1 hi2 hi3
  have heS01 : edgeCountBetween G S0 S1 =
      edgeCountBetween G L R + (∑ z ∈ C0, degIn G R z) + (∑ z ∈ C1, degIn G L z) := by
    rw [edgeCountBetween_union_left G L C0 (R ∪ C1) (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hLC'),
        edgeCountBetween_union_right G L R C1 (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hRC'),
        edgeCountBetween_union_right G C0 R C1 (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hRC'),
        edgeCountBetween_zero_of_indep G C0 C1
          (fun x hx y hy => hC'i x (Finset.mem_filter.1 hx).1 y (Finset.mem_filter.1 hy).1),
        add_zero, edgeCountBetween_eq_sum_degIn_right G L C1,
        edgeCountBetween_eq_sum_degIn_left G C0 R]
    omega
  have heS23 : edgeCountBetween G S2 S3 =
      edgeCountBetween G A' B' + (∑ z ∈ C2, degIn G B' z) + (∑ z ∈ C3, degIn G A' z) := by
    rw [edgeCountBetween_union_left G A' C2 (B' ∪ C3) (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hA'C'),
        edgeCountBetween_union_right G A' B' C3 (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hB'C'),
        edgeCountBetween_union_right G C2 B' C3 (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hB'C'),
        edgeCountBetween_zero_of_indep G C2 C3
          (fun x hx y hy => hC'i x (Finset.mem_filter.1 hx).1 y (Finset.mem_filter.1 hy).1),
        add_zero, edgeCountBetween_eq_sum_degIn_right G A' C3,
        edgeCountBetween_eq_sum_degIn_left G C2 B']
    omega
  have hsum_part : ∑ z ∈ C', sdAttachGain G col u v c z (f z) =
      (∑ z ∈ C0, degIn G R z) + (∑ z ∈ C1, degIn G L z) +
      (∑ z ∈ C2, degIn G B' z) + (∑ z ∈ C3, degIn G A' z) := by
    have hsplit : C' = C0 ∪ (C1 ∪ (C2 ∪ (C3 ∪ C4))) := by
      ext z
      simp only [C0, C1, C2, C3, C4, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hz
        rcases fin5_cases (f z) with h | h | h | h | h
        · exact Or.inl ⟨hz, h⟩
        · exact Or.inr (Or.inl ⟨hz, h⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨hz, h⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hz, h⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hz, h⟩)))
      · rintro (⟨hz, _⟩ | ⟨hz, _⟩ | ⟨hz, _⟩ | ⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
    have hd34 : Disjoint C3 C4 := hCjk (by decide)
    have hd234 : Disjoint C2 (C3 ∪ C4) :=
      Finset.disjoint_union_right.2 ⟨hCjk (by decide), hCjk (by decide)⟩
    have hd1234 : Disjoint C1 (C2 ∪ (C3 ∪ C4)) :=
      Finset.disjoint_union_right.2 ⟨hCjk (by decide),
        Finset.disjoint_union_right.2 ⟨hCjk (by decide), hCjk (by decide)⟩⟩
    have hd01234 : Disjoint C0 (C1 ∪ (C2 ∪ (C3 ∪ C4))) :=
      Finset.disjoint_union_right.2 ⟨hCjk (by decide),
        Finset.disjoint_union_right.2 ⟨hCjk (by decide),
          Finset.disjoint_union_right.2 ⟨hCjk (by decide), hCjk (by decide)⟩⟩⟩
    rw [hsplit, Finset.sum_union hd01234, Finset.sum_union hd1234,
        Finset.sum_union hd234, Finset.sum_union hd34]
    have s0 : ∑ z ∈ C0, sdAttachGain G col u v c z (f z) = ∑ z ∈ C0, degIn G R z :=
      Finset.sum_congr rfl fun z hz => by
        rw [(Finset.mem_filter.1 hz).2]; simp [sdAttachGain, R]
    have s1 : ∑ z ∈ C1, sdAttachGain G col u v c z (f z) = ∑ z ∈ C1, degIn G L z :=
      Finset.sum_congr rfl fun z hz => by
        rw [(Finset.mem_filter.1 hz).2]; simp [sdAttachGain, L]
    have s2 : ∑ z ∈ C2, sdAttachGain G col u v c z (f z) = ∑ z ∈ C2, degIn G B' z :=
      Finset.sum_congr rfl fun z hz => by
        rw [(Finset.mem_filter.1 hz).2]; simp [sdAttachGain, B', U]
    have s3 : ∑ z ∈ C3, sdAttachGain G col u v c z (f z) = ∑ z ∈ C3, degIn G A' z :=
      Finset.sum_congr rfl fun z hz => by
        rw [(Finset.mem_filter.1 hz).2]; simp [sdAttachGain, A', U]
    have s4 : ∑ z ∈ C4, sdAttachGain G col u v c z (f z) = 0 :=
      Finset.sum_eq_zero fun z hz => by
        rw [(Finset.mem_filter.1 hz).2]; simp [sdAttachGain]
    rw [s0, s1, s2, s3, s4, add_zero]
    omega
  omega

/-- Greedy attachment bound for the symmetric-difference two-starting-point rule `SD(u, v)`. -/
theorem sd_greedy_bound {V : Type} [Fintype V] (G : SimpleGraph V) (n : ℕ)
    (hG : G.CliqueFree 3) (col : V → Fin 3) (hcol : ∀ x y, G.Adj x y → col x ≠ col y)
    (hblocks : disjointBipartiteBound G n) (u v : V) (c : Fin 3) :
    2 * n ^ 2 + 1 +
      edgeCountBetween G (sdLeft G u v) (sdRight G u v) +
      edgeCountBetween G (sdRem G u v ∩ cls col (c + 1)) (sdRem G u v ∩ cls col (c + 2)) +
      ∑ z ∈ sdRem G u v ∩ cls col c, sdGreedyGain G col u v c z <
      G.edgeFinset.card := by
  let f : V → Fin 5 := fun z =>
    if sdLegal G col u v c z 0 ∧ sdOptGain G col u v c z 0 = sdGreedyGain G col u v c z then 0
    else if sdLegal G col u v c z 1 ∧ sdOptGain G col u v c z 1 = sdGreedyGain G col u v c z then 1
    else if sdLegal G col u v c z 2 ∧ sdOptGain G col u v c z 2 = sdGreedyGain G col u v c z then 2
    else if sdLegal G col u v c z 3 ∧ sdOptGain G col u v c z 3 = sdGreedyGain G col u v c z then 3
    else 4
  have hf_legal : ∀ z, sdLegal G col u v c z (f z) := by
    intro z
    dsimp only [f]
    by_cases h0 : sdLegal G col u v c z 0 ∧ sdOptGain G col u v c z 0 = sdGreedyGain G col u v c z
    · rw [if_pos h0]; exact h0.1
    · rw [if_neg h0]
      by_cases h1 : sdLegal G col u v c z 1 ∧ sdOptGain G col u v c z 1 = sdGreedyGain G col u v c z
      · rw [if_pos h1]; exact h1.1
      · rw [if_neg h1]
        by_cases h2 : sdLegal G col u v c z 2 ∧ sdOptGain G col u v c z 2 = sdGreedyGain G col u v c z
        · rw [if_pos h2]; exact h2.1
        · rw [if_neg h2]
          by_cases h3 : sdLegal G col u v c z 3 ∧ sdOptGain G col u v c z 3 = sdGreedyGain G col u v c z
          · rw [if_pos h3]; exact h3.1
          · rw [if_neg h3]; simp [sdLegal]
  have hf_gain : ∀ z, sdAttachGain G col u v c z (f z) = sdGreedyGain G col u v c z := by
    intro z
    dsimp only [f]
    by_cases h0 : sdLegal G col u v c z 0 ∧ sdOptGain G col u v c z 0 = sdGreedyGain G col u v c z
    · rw [if_pos h0]; have := h0.2; simp only [sdOptGain, if_pos h0.1] at this; exact this
    · rw [if_neg h0]
      by_cases h1 : sdLegal G col u v c z 1 ∧ sdOptGain G col u v c z 1 = sdGreedyGain G col u v c z
      · rw [if_pos h1]; have := h1.2; simp only [sdOptGain, if_pos h1.1] at this; exact this
      · rw [if_neg h1]
        by_cases h2 : sdLegal G col u v c z 2 ∧ sdOptGain G col u v c z 2 = sdGreedyGain G col u v c z
        · rw [if_pos h2]; have := h2.2; simp only [sdOptGain, if_pos h2.1] at this; exact this
        · rw [if_neg h2]
          by_cases h3 : sdLegal G col u v c z 3 ∧ sdOptGain G col u v c z 3 = sdGreedyGain G col u v c z
          · rw [if_pos h3]; have := h3.2; simp only [sdOptGain, if_pos h3.1] at this; exact this
          · rw [if_neg h3]
            have hM_cases : sdGreedyGain G col u v c z = sdOptGain G col u v c z 0 ∨
                sdGreedyGain G col u v c z = sdOptGain G col u v c z 1 ∨
                sdGreedyGain G col u v c z = sdOptGain G col u v c z 2 ∨
                sdGreedyGain G col u v c z = sdOptGain G col u v c z 3 := by
              dsimp only [sdGreedyGain]; omega
            have hM_zero : sdGreedyGain G col u v c z = 0 := by
              rcases hM_cases with heq | heq | heq | heq
              · by_cases hl : sdLegal G col u v c z 0
                · exact (h0 ⟨hl, heq.symm⟩).elim
                · rw [heq]; simp [sdOptGain, hl]
              · by_cases hl : sdLegal G col u v c z 1
                · exact (h1 ⟨hl, heq.symm⟩).elim
                · rw [heq]; simp [sdOptGain, hl]
              · by_cases hl : sdLegal G col u v c z 2
                · exact (h2 ⟨hl, heq.symm⟩).elim
                · rw [heq]; simp [sdOptGain, hl]
              · by_cases hl : sdLegal G col u v c z 3
                · exact (h3 ⟨hl, heq.symm⟩).elim
                · rw [heq]; simp [sdOptGain, hl]
            simp [sdAttachGain, hM_zero]
  have hbound := sd_blocks_bound G n hG col hcol hblocks u v c f (fun z _ => hf_legal z)
  rwa [Finset.sum_congr rfl (fun z _ => hf_gain z)] at hbound

private lemma sdLeft_subset_AB {V : Type} [Fintype V] (G : SimpleGraph V) (col : V → Fin 3)
    (hcol : ∀ x y, G.Adj x y → col x ≠ col y) {c : Fin 3} {u v : V}
    (hu : u ∈ cls col c) {x : V} (hx : x ∈ sdLeft G u v) :
    x ∈ cls col (c + 1) ∪ cls col (c + 2) := by
  have hux : G.Adj u x := (mem_neighborFinset _ _ _).1 (Finset.mem_sdiff.1 hx).1
  have hne : col x ≠ c := by
    intro hxc
    exact hcol u x hux ((Finset.mem_filter.1 hu).2.trans hxc.symm)
  rcases fin3_exhaust c (col x) with h | h | h
  · exact (hne h).elim
  · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)

private lemma sdRight_subset_AB {V : Type} [Fintype V] (G : SimpleGraph V) (col : V → Fin 3)
    (hcol : ∀ x y, G.Adj x y → col x ≠ col y) {c : Fin 3} {u v : V}
    (hv : v ∈ cls col c) {x : V} (hx : x ∈ sdRight G u v) :
    x ∈ cls col (c + 1) ∪ cls col (c + 2) :=
  sdLeft_subset_AB G col hcol hv (by simpa [sdLeft, sdRight] using hx)

/-- Exact double-counting identity for the bare (unattached) edges retained by `SD(u, v)`
    over all pairs `(u, v) ∈ C × C` in a color class `C`. -/
theorem sd_same_color_subset_bare_sum_eq {V : Type} [Fintype V] (G : SimpleGraph V)
    (hG : G.CliqueFree 3) (col : V → Fin 3) (hcol : ∀ x y, G.Adj x y → col x ≠ col y)
    (c : Fin 3) (C : Finset V) (hC : C ⊆ cls col c) :
    let A := cls col (c + 1)
    let B := cls col (c + 2)
    ∑ u ∈ C, ∑ v ∈ C,
      (edgeCountBetween G (sdLeft G u v) (sdRight G u v) +
       edgeCountBetween G (sdRem G u v ∩ A) (sdRem G u v ∩ B)) =
    ∑ p ∈ (A ×ˢ B).filter (fun p => G.Adj p.1 p.2),
      ((degIn G C p.1 + degIn G C p.2) ^ 2 + (C.card - (degIn G C p.1 + degIn G C p.2)) ^ 2) := by
  intro A B
  set EAB := (A ×ˢ B).filter (fun p => G.Adj p.1 p.2)
  obtain ⟨_, _, hc12⟩ := fin3_distinct c
  have hAB : Disjoint A B := cls_disjoint col hc12
  have hAi : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y := cls_indep G col hcol (c + 1)
  have hBi : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y := cls_indep G col hcol (c + 2)
  have hLR_eq : ∀ u ∈ C, ∀ v ∈ C,
      edgeCountBetween G (sdLeft G u v) (sdRight G u v) =
      ∑ p ∈ EAB, ((if p.1 ∈ sdLeft G u v ∧ p.2 ∈ sdRight G u v then 1 else 0) +
                  (if p.2 ∈ sdLeft G u v ∧ p.1 ∈ sdRight G u v then 1 else 0)) := by
    intro u hu v hv
    rw [Finset.sum_add_distrib, ← Finset.card_filter, ← Finset.card_filter]
    set P1 := EAB.filter (fun p => p.1 ∈ sdLeft G u v ∧ p.2 ∈ sdRight G u v)
    set P2 := EAB.filter (fun p => p.2 ∈ sdLeft G u v ∧ p.1 ∈ sdRight G u v)
    set P2' := P2.image Prod.swap
    have hP2' : P2'.card = P2.card := Finset.card_image_of_injective P2 Prod.swap_injective
    have hdisjP : Disjoint P1 P2' := by
      refine Finset.disjoint_left.2 fun q hq1 hq2 => ?_
      rw [Finset.mem_image] at hq2
      rcases hq2 with ⟨p, hp, hp_eq⟩
      have hqA : q.1 ∈ A := (Finset.mem_product.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hq1).1).1).1
      have hpB : p.2 ∈ B := (Finset.mem_product.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).1).2
      have hq1_eq : p.2 = q.1 := by rw [← hp_eq]; rfl
      exact Finset.disjoint_left.1 hAB hqA (hq1_eq ▸ hpB)
    have hun : ((sdLeft G u v ×ˢ sdRight G u v).filter (fun p => G.Adj p.1 p.2)) = P1 ∪ P2' := by
      ext q
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, P1, P2', P2, EAB,
        Finset.mem_image, Prod.exists, Prod.swap_prod_mk]
      constructor
      · rintro ⟨⟨hqL, hqR⟩, hq_adj⟩
        rcases Finset.mem_union.1 (sdLeft_subset_AB G col hcol (hC hu) hqL) with hq1A | hq1B <;>
          rcases Finset.mem_union.1 (sdRight_subset_AB G col hcol (hC hv) hqR) with hq2A | hq2B
        · exact (hAi q.1 hq1A q.2 hq2A hq_adj).elim
        · exact Or.inl ⟨⟨⟨hq1A, hq2B⟩, hq_adj⟩, hqL, hqR⟩
        · refine Or.inr ⟨q.2, q.1, ⟨⟨⟨hq2A, hq1B⟩, hq_adj.symm⟩, hqL, hqR⟩, ?_⟩
          cases q; rfl
        · exact (hBi q.1 hq1B q.2 hq2B hq_adj).elim
      · rintro (⟨⟨⟨_, _⟩, hadj⟩, hqL, hqR⟩ | ⟨a, b, ⟨⟨⟨_, _⟩, hadj⟩, hbL, haR⟩, hab⟩)
        · exact ⟨⟨hqL, hqR⟩, hadj⟩
        · cases hab
          exact ⟨⟨hbL, haR⟩, hadj.symm⟩
    dsimp only [edgeCountBetween]
    rw [hun, Finset.card_union_of_disjoint hdisjP, hP2']
  have hRem_eq : ∀ u v : V,
      edgeCountBetween G (sdRem G u v ∩ A) (sdRem G u v ∩ B) =
      ∑ p ∈ EAB, (if p.1 ∈ sdRem G u v ∧ p.2 ∈ sdRem G u v then 1 else 0) := by
    intro u v
    rw [← Finset.card_filter]
    dsimp only [edgeCountBetween]
    congr 1
    ext p
    simp only [EAB, Finset.mem_filter, Finset.mem_product, Finset.mem_inter]
    tauto
  have h_rearrange :
      ∑ u ∈ C, ∑ v ∈ C,
        (edgeCountBetween G (sdLeft G u v) (sdRight G u v) +
         edgeCountBetween G (sdRem G u v ∩ A) (sdRem G u v ∩ B)) =
      ∑ p ∈ EAB, ∑ u ∈ C, ∑ v ∈ C,
        (((if p.1 ∈ sdLeft G u v ∧ p.2 ∈ sdRight G u v then (1 : ℕ) else 0) +
          (if p.2 ∈ sdLeft G u v ∧ p.1 ∈ sdRight G u v then 1 else 0)) +
          (if p.1 ∈ sdRem G u v ∧ p.2 ∈ sdRem G u v then 1 else 0)) := by
    have hterm : ∀ u ∈ C, ∑ v ∈ C,
        (edgeCountBetween G (sdLeft G u v) (sdRight G u v) +
         edgeCountBetween G (sdRem G u v ∩ A) (sdRem G u v ∩ B)) =
        ∑ v ∈ C, ∑ p ∈ EAB,
          (((if p.1 ∈ sdLeft G u v ∧ p.2 ∈ sdRight G u v then (1 : ℕ) else 0) +
            (if p.2 ∈ sdLeft G u v ∧ p.1 ∈ sdRight G u v then 1 else 0)) +
            (if p.1 ∈ sdRem G u v ∧ p.2 ∈ sdRem G u v then 1 else 0)) := by
      intro u hu
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [hLR_eq u hu v hv, hRem_eq u v, ← Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl hterm]
    have hswap1 :
        ∑ u ∈ C, ∑ v ∈ C, ∑ p ∈ EAB,
          (((if p.1 ∈ sdLeft G u v ∧ p.2 ∈ sdRight G u v then (1 : ℕ) else 0) +
            (if p.2 ∈ sdLeft G u v ∧ p.1 ∈ sdRight G u v then 1 else 0)) +
            (if p.1 ∈ sdRem G u v ∧ p.2 ∈ sdRem G u v then 1 else 0)) =
        ∑ u ∈ C, ∑ p ∈ EAB, ∑ v ∈ C,
          (((if p.1 ∈ sdLeft G u v ∧ p.2 ∈ sdRight G u v then (1 : ℕ) else 0) +
            (if p.2 ∈ sdLeft G u v ∧ p.1 ∈ sdRight G u v then 1 else 0)) +
            (if p.1 ∈ sdRem G u v ∧ p.2 ∈ sdRem G u v then 1 else 0)) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hswap1, Finset.sum_comm]
  rw [h_rearrange]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp_adj : G.Adj p.1 p.2 := (Finset.mem_filter.1 hp).2
  set Na := C.filter (G.Adj p.1)
  set Nb := C.filter (G.Adj p.2)
  have hNaNb_disj : Disjoint Na Nb :=
    Finset.disjoint_filter.2 fun w _ hwa hwb => tri hG hp_adj hwa hwb
  set M := Na ∪ Nb
  set N0 := C \ M
  have hM_card : M.card = degIn G C p.1 + degIn G C p.2 :=
    Finset.card_union_of_disjoint hNaNb_disj
  have hM_sub : M ⊆ C := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hN0_card : N0.card = C.card - (degIn G C p.1 + degIn G C p.2) := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.2 hM_sub, hM_card]
  have hpoint : ∀ u ∈ C, ∀ v ∈ C,
      ((if p.1 ∈ sdLeft G u v ∧ p.2 ∈ sdRight G u v then (1 : ℕ) else 0) +
       (if p.2 ∈ sdLeft G u v ∧ p.1 ∈ sdRight G u v then 1 else 0)) +
       (if p.1 ∈ sdRem G u v ∧ p.2 ∈ sdRem G u v then 1 else 0) =
      if (u ∈ M ∧ v ∈ M) ∨ (u ∈ N0 ∧ v ∈ N0) then 1 else 0 := by
    intro u hu v hv
    have hL_iff : ∀ x y w, x ∈ sdLeft G y w ↔ G.Adj y x ∧ ¬ G.Adj w x := by
      intro x y w; simp [sdLeft, mem_neighborFinset]
    have hR_iff : ∀ x y w, x ∈ sdRight G y w ↔ G.Adj w x ∧ ¬ G.Adj y x := by
      intro x y w; simp [sdRight, mem_neighborFinset]
    have hU_iff : ∀ x y w, x ∈ sdRem G y w ↔ (G.Adj y x ↔ G.Adj w x) := by
      intro x y w
      simp only [sdRem, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
        hL_iff, hR_iff]
      tauto
    have hu_cases : (u ∈ Na ∧ ¬ G.Adj p.2 u) ∨ (u ∈ Nb ∧ ¬ G.Adj p.1 u) ∨
        (u ∈ N0 ∧ ¬ G.Adj p.1 u ∧ ¬ G.Adj p.2 u) := by
      by_cases h1 : G.Adj p.1 u
      · exact Or.inl ⟨Finset.mem_filter.2 ⟨hu, h1⟩, fun h2 => tri hG hp_adj h1 h2⟩
      · by_cases h2 : G.Adj p.2 u
        · exact Or.inr (Or.inl ⟨Finset.mem_filter.2 ⟨hu, h2⟩, h1⟩)
        · refine Or.inr (Or.inr ⟨Finset.mem_sdiff.2 ⟨hu, ?_⟩, h1, h2⟩)
          simp [M, Na, Nb, Finset.mem_union, Finset.mem_filter, h1, h2]
    have hv_cases : (v ∈ Na ∧ ¬ G.Adj p.2 v) ∨ (v ∈ Nb ∧ ¬ G.Adj p.1 v) ∨
        (v ∈ N0 ∧ ¬ G.Adj p.1 v ∧ ¬ G.Adj p.2 v) := by
      by_cases h1 : G.Adj p.1 v
      · exact Or.inl ⟨Finset.mem_filter.2 ⟨hv, h1⟩, fun h2 => tri hG hp_adj h1 h2⟩
      · by_cases h2 : G.Adj p.2 v
        · exact Or.inr (Or.inl ⟨Finset.mem_filter.2 ⟨hv, h2⟩, h1⟩)
        · refine Or.inr (Or.inr ⟨Finset.mem_sdiff.2 ⟨hv, ?_⟩, h1, h2⟩)
          simp [M, Na, Nb, Finset.mem_union, Finset.mem_filter, h1, h2]
    have hNa_M : Na ⊆ M := Finset.subset_union_left
    have hNb_M : Nb ⊆ M := Finset.subset_union_right
    have hMN0 : Disjoint M N0 := disjoint_sdiff_self_right
    rcases hu_cases with ⟨huA, huB'⟩ | ⟨huB, huA'⟩ | ⟨hu0, huA', huB'⟩ <;>
      rcases hv_cases with ⟨hvA, hvB'⟩ | ⟨hvB, hvA'⟩ | ⟨hv0, hvA', hvB'⟩
    · have hu1 : G.Adj u p.1 := (Finset.mem_filter.1 huA).2.symm
      have hv1 : G.Adj v p.1 := (Finset.mem_filter.1 hvA).2.symm
      have hu2 : ¬ G.Adj u p.2 := fun h => huB' h.symm
      have hv2 : ¬ G.Adj v p.2 := fun h => hvB' h.symm
      simp [hL_iff, hR_iff, hU_iff, hu1, hv1, hu2, hv2, hNa_M huA, hNa_M hvA]
    · have hu1 : G.Adj u p.1 := (Finset.mem_filter.1 huA).2.symm
      have hv2 : G.Adj v p.2 := (Finset.mem_filter.1 hvB).2.symm
      have hu2 : ¬ G.Adj u p.2 := fun h => huB' h.symm
      have hv1 : ¬ G.Adj v p.1 := fun h => hvA' h.symm
      simp [hL_iff, hR_iff, hU_iff, hu1, hv1, hu2, hv2, hNa_M huA, hNb_M hvB]
    · have hu1 : G.Adj u p.1 := (Finset.mem_filter.1 huA).2.symm
      have hv1 : ¬ G.Adj v p.1 := fun h => hvA' h.symm
      have hu2 : ¬ G.Adj u p.2 := fun h => huB' h.symm
      have hv2 : ¬ G.Adj v p.2 := fun h => hvB' h.symm
      have hvNM : v ∉ M := Finset.disjoint_right.1 hMN0 hv0
      have huN0 : u ∉ N0 := Finset.disjoint_left.1 hMN0 (hNa_M huA)
      simp [hL_iff, hR_iff, hU_iff, hu1, hv1, hu2, hv2, hvNM, huN0]
    · have hu2 : G.Adj u p.2 := (Finset.mem_filter.1 huB).2.symm
      have hv1 : G.Adj v p.1 := (Finset.mem_filter.1 hvA).2.symm
      have hu1 : ¬ G.Adj u p.1 := fun h => huA' h.symm
      have hv2 : ¬ G.Adj v p.2 := fun h => hvB' h.symm
      simp [hL_iff, hR_iff, hU_iff, hu1, hv1, hu2, hv2, hNb_M huB, hNa_M hvA]
    · have hu2 : G.Adj u p.2 := (Finset.mem_filter.1 huB).2.symm
      have hv2 : G.Adj v p.2 := (Finset.mem_filter.1 hvB).2.symm
      have hu1 : ¬ G.Adj u p.1 := fun h => huA' h.symm
      have hv1 : ¬ G.Adj v p.1 := fun h => hvA' h.symm
      simp [hL_iff, hR_iff, hU_iff, hu1, hv1, hu2, hv2, hNb_M huB, hNb_M hvB]
    · have hu2 : G.Adj u p.2 := (Finset.mem_filter.1 huB).2.symm
      have hv1 : ¬ G.Adj v p.1 := fun h => hvA' h.symm
      have hu1 : ¬ G.Adj u p.1 := fun h => huA' h.symm
      have hv2 : ¬ G.Adj v p.2 := fun h => hvB' h.symm
      have hvNM : v ∉ M := Finset.disjoint_right.1 hMN0 hv0
      have huN0 : u ∉ N0 := Finset.disjoint_left.1 hMN0 (hNb_M huB)
      simp [hL_iff, hR_iff, hU_iff, hu1, hv1, hu2, hv2, hvNM, huN0]
    · have hu1 : ¬ G.Adj u p.1 := fun h => huA' h.symm
      have hu2 : ¬ G.Adj u p.2 := fun h => huB' h.symm
      have hv1 : G.Adj v p.1 := (Finset.mem_filter.1 hvA).2.symm
      have hv2 : ¬ G.Adj v p.2 := fun h => hvB' h.symm
      have huNM : u ∉ M := Finset.disjoint_right.1 hMN0 hu0
      have hvN0 : v ∉ N0 := Finset.disjoint_left.1 hMN0 (hNa_M hvA)
      simp [hL_iff, hR_iff, hU_iff, hu1, hv1, hu2, hv2, huNM, hvN0]
    · have hu1 : ¬ G.Adj u p.1 := fun h => huA' h.symm
      have hu2 : ¬ G.Adj u p.2 := fun h => huB' h.symm
      have hv2 : G.Adj v p.2 := (Finset.mem_filter.1 hvB).2.symm
      have hv1 : ¬ G.Adj v p.1 := fun h => hvA' h.symm
      have huNM : u ∉ M := Finset.disjoint_right.1 hMN0 hu0
      have hvN0 : v ∉ N0 := Finset.disjoint_left.1 hMN0 (hNb_M hvB)
      simp [hL_iff, hR_iff, hU_iff, hu1, hv1, hu2, hv2, huNM, hvN0]
    · have hu1 : ¬ G.Adj u p.1 := fun h => huA' h.symm
      have hu2 : ¬ G.Adj u p.2 := fun h => huB' h.symm
      have hv1 : ¬ G.Adj v p.1 := fun h => hvA' h.symm
      have hv2 : ¬ G.Adj v p.2 := fun h => hvB' h.symm
      simp [hL_iff, hR_iff, hU_iff, hu1, hv1, hu2, hv2, hu0, hv0]
  have hsum_eq :
      (∑ u ∈ C, ∑ v ∈ C,
        (((if p.1 ∈ sdLeft G u v ∧ p.2 ∈ sdRight G u v then (1 : ℕ) else 0) +
          (if p.2 ∈ sdLeft G u v ∧ p.1 ∈ sdRight G u v then 1 else 0)) +
          (if p.1 ∈ sdRem G u v ∧ p.2 ∈ sdRem G u v then 1 else 0))) =
      ∑ u ∈ C, ∑ v ∈ C, (if (u ∈ M ∧ v ∈ M) ∨ (u ∈ N0 ∧ v ∈ N0) then 1 else 0) :=
    Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => hpoint u hu v hv
  rw [hsum_eq, ← Finset.sum_product']
  have hMN0_disj : Disjoint (M ×ˢ M) (N0 ×ˢ N0) := by
    refine Finset.disjoint_left.2 fun q hq1 hq2 => ?_
    rw [Finset.mem_product] at hq1 hq2
    exact Finset.disjoint_left.1 disjoint_sdiff_self_right hq1.1 hq2.1
  have hsub_prod : M ×ˢ M ∪ N0 ×ˢ N0 ⊆ C ×ˢ C :=
    Finset.union_subset (Finset.product_subset_product hM_sub hM_sub)
      (Finset.product_subset_product Finset.sdiff_subset Finset.sdiff_subset)
  have hfilter_eq : (C ×ˢ C).filter (fun q => (q.1 ∈ M ∧ q.2 ∈ M) ∨ (q.1 ∈ N0 ∧ q.2 ∈ N0)) =
      M ×ˢ M ∪ N0 ×ˢ N0 := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union]
    constructor
    · rintro ⟨_, h⟩; exact h
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨⟨hM_sub h1, hM_sub h2⟩, Or.inl ⟨h1, h2⟩⟩
      · exact ⟨⟨Finset.sdiff_subset h1, Finset.sdiff_subset h2⟩, Or.inr ⟨h1, h2⟩⟩
  rw [← Finset.card_filter, hfilter_eq, Finset.card_union_of_disjoint hMN0_disj,
      Finset.card_product, Finset.card_product, hM_card, hN0_card, sq, sq]

/-- The block cap also bounds the moment after restricting both anchors to any
    subset of one color class. The greedy attachments are included. -/
theorem sd_same_color_subset_moment_with_attachments_le_cap {V : Type} [Fintype V]
    (G : SimpleGraph V) (n : ℕ)
    (hG : G.CliqueFree 3) (col : V → Fin 3) (hcol : ∀ x y, G.Adj x y → col x ≠ col y)
    (hblocks : disjointBipartiteBound G n) (c : Fin 3) (Q : Finset V) (hQ : Q ⊆ cls col c) :
    let A := cls col (c + 1)
    let B := cls col (c + 2)
    (∑ p ∈ (A ×ˢ B).filter (fun p => G.Adj p.1 p.2),
      ((degIn G Q p.1 + degIn G Q p.2) ^ 2 + (Q.card - (degIn G Q p.1 + degIn G Q p.2)) ^ 2)) +
      (∑ u ∈ Q, ∑ v ∈ Q, ∑ z ∈ sdRem G u v ∩ cls col c, sdGreedyGain G col u v c z) ≤
      Q.card ^ 2 * (G.edgeFinset.card - (2 * n ^ 2 + 2)) := by
  intro A B
  rw [← sd_same_color_subset_bare_sum_eq G hG col hcol c Q hQ]
  simp only [← Finset.sum_add_distrib]
  let cap := G.edgeFinset.card - (2 * n ^ 2 + 2)
  have hpoint (u v : V) :
      edgeCountBetween G (sdLeft G u v) (sdRight G u v) +
      edgeCountBetween G (sdRem G u v ∩ A) (sdRem G u v ∩ B) +
      (∑ z ∈ sdRem G u v ∩ cls col c, sdGreedyGain G col u v c z) ≤ cap := by
    have h := sd_greedy_bound G n hG col hcol hblocks u v c
    dsimp only [cap, A, B]
    omega
  calc
    _ ≤ ∑ _u ∈ Q, ∑ _v ∈ Q, cap :=
      Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hpoint u v
    _ = _ := by simp [pow_two, mul_assoc, cap]

/-- Retained edges in the same-color symmetric-difference construction, including
    all legal greedy attachments. -/
noncomputable def sdSameColorScore {V : Type} [Fintype V] (G : SimpleGraph V)
    (col : V → Fin 3) (c : Fin 3) (u v : V) : ℕ :=
  edgeCountBetween G (sdLeft G u v) (sdRight G u v) +
    edgeCountBetween G (sdRem G u v ∩ cls col (c + 1)) (sdRem G u v ∩ cls col (c + 2)) +
    ∑ z ∈ sdRem G u v ∩ cls col c, sdGreedyGain G col u v c z

private lemma sdGreedyGain_le_pair_difference {V : Type} [Fintype V] (G : SimpleGraph V)
    (col : V → Fin 3) (c : Fin 3) (u v z : V) :
    sdGreedyGain G col u v c z ≤
      max (Int.natAbs ((degIn G (sdLeft G u v) z : ℤ) - degIn G (sdRight G u v) z))
          (Int.natAbs ((degIn G (sdRem G u v ∩ cls col (c + 1)) z : ℤ) -
            degIn G (sdRem G u v ∩ cls col (c + 2)) z)) := by
  have empty (S : Finset V) (h : ∀ x ∈ S, ¬ G.Adj z x) : degIn G S z = 0 := by
    simp [degIn, Finset.filter_eq_empty_iff.mpr h]
  have forward (S T : Finset V) :
      (if ∀ x ∈ S, ¬ G.Adj z x then degIn G T z else 0) ≤
        Int.natAbs ((degIn G S z : ℤ) - degIn G T z) := by
    split_ifs with h
    · simp [empty S h]
    · exact Nat.zero_le _
  have backward (S T : Finset V) :
      (if ∀ x ∈ T, ¬ G.Adj z x then degIn G S z else 0) ≤
        Int.natAbs ((degIn G S z : ℤ) - degIn G T z) := by
    split_ifs with h
    · simp [empty T h]
    · exact Nat.zero_le _
  unfold sdGreedyGain
  simp only [max_le_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply le_trans _ (le_max_left _ _)
    simpa [sdOptGain, sdAttachGain, sdLegal] using forward (sdLeft G u v) (sdRight G u v)
  · apply le_trans _ (le_max_left _ _)
    simpa [sdOptGain, sdAttachGain, sdLegal] using backward (sdLeft G u v) (sdRight G u v)
  · apply le_trans _ (le_max_right _ _)
    simpa [sdOptGain, sdAttachGain, sdLegal] using
      forward (sdRem G u v ∩ cls col (c + 1)) (sdRem G u v ∩ cls col (c + 2))
  · apply le_trans _ (le_max_right _ _)
    simpa [sdOptGain, sdAttachGain, sdLegal] using
      backward (sdRem G u v ∩ cls col (c + 1)) (sdRem G u v ∩ cls col (c + 2))

/-- For the same anchors, twice the cheaper pair cut plus the retained block
    edges is at most the edge count. -/
theorem same_color_pair_min_add_sd_le {V : Type} [Fintype V]
    (G : SimpleGraph V) (hG : G.CliqueFree 3) (col : V → Fin 3)
    (hcol : ∀ x y, G.Adj x y → col x ≠ col y) {c : Fin 3} {u v : V}
    (hu : u ∈ cls col c) (hv : v ∈ cls col c) :
    2 * min (Erdos23ThreeColOptHalfNS.sameColNonEdgeNS0 G col c u v)
            (Erdos23ThreeColOptHalfNS.sameColNonEdgeNS1 G col c u v) +
      sdSameColorScore G col c u v ≤ G.edgeFinset.card := by
  let gap (z : V) :=
    max (Int.natAbs ((degIn G (sdLeft G u v) z : ℤ) - degIn G (sdRight G u v) z))
        (Int.natAbs ((degIn G (sdRem G u v ∩ cls col (c + 1)) z : ℤ) -
          degIn G (sdRem G u v ∩ cls col (c + 2)) z))
  have hsum : (∑ z ∈ sdRem G u v ∩ cls col c, sdGreedyGain G col u v c z) ≤
      ∑ z ∈ cls col c, gap z := by
    calc
      _ ≤ ∑ z ∈ sdRem G u v ∩ cls col c, gap z :=
        Finset.sum_le_sum fun z _ => sdGreedyGain_le_pair_difference G col c u v z
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        (fun _ _ _ => Nat.zero_le _)
  have rem (i : Fin 3) : sdRem G u v ∩ cls col i =
      cls col i \ (sdLeft G u v ∪ sdRight G u v) := by
    ext x
    simp [sdRem, and_comm]
  have hidentity := Erdos23ThreeColOptHalfNS.same_col_nonedge_ns_two_cut_eq G hG col hcol hu hv
  have hid :
      Erdos23ThreeColOptHalfNS.sameColNonEdgeNS0 G col c u v +
      Erdos23ThreeColOptHalfNS.sameColNonEdgeNS1 G col c u v +
      edgeCountBetween G (sdLeft G u v) (sdRight G u v) +
      edgeCountBetween G (sdRem G u v ∩ cls col (c + 1)) (sdRem G u v ∩ cls col (c + 2)) +
      (∑ z ∈ cls col c, gap z) = G.edgeFinset.card := by
    simp only [gap, rem]
    exact hidentity
  unfold sdSameColorScore
  omega

theorem same_color_pair_min_le_of_sd_over_cap {V : Type} [Fintype V]
    (G : SimpleGraph V) (hG : G.CliqueFree 3) (col : V → Fin 3)
    (hcol : ∀ x y, G.Adj x y → col x ≠ col y) {c : Fin 3} {u v : V}
    (hu : u ∈ cls col c) (hv : v ∈ cls col c) (n : ℕ)
    (hwin : G.edgeFinset.card - (2 * n ^ 2 + 2) < sdSameColorScore G col c u v) :
    min (Erdos23ThreeColOptHalfNS.sameColNonEdgeNS0 G col c u v)
        (Erdos23ThreeColOptHalfNS.sameColNonEdgeNS1 G col c u v) ≤ n ^ 2 := by
  have h := same_color_pair_min_add_sd_le G hG col hcol hu hv
  omega

end
end
end Erdos23ThreeColSD

namespace Erdos23ThreeColBalancedMaster

open SimpleGraph Finset

section

open scoped Classical

lemma cls_low_eq_opt {V : Type} [Fintype V] (col : V → Fin 3) (i : Fin 3) :
    Erdos23ThreeColLowImb.cls col i = Erdos23ThreeColOptHalfNS.cls col i := rfl

lemma cls_sd_eq_opt {V : Type} [Fintype V] (col : V → Fin 3) (i : Fin 3) :
    Erdos23ThreeColSD.cls col i = Erdos23ThreeColOptHalfNS.cls col i := rfl

lemma d1_low_eq_opt {V : Type} [Fintype V] (G : SimpleGraph V) (col : V → Fin 3) (x : V) :
    Erdos23ThreeColLowImb.d1 G col x = Erdos23ThreeColOptHalfNS.d1 G col x := rfl

lemma d2_low_eq_opt {V : Type} [Fintype V] (G : SimpleGraph V) (col : V → Fin 3) (x : V) :
    Erdos23ThreeColLowImb.d2 G col x = Erdos23ThreeColOptHalfNS.d2 G col x := rfl

lemma univ_cls_three {V : Type} [Fintype V] (col : V → Fin 3) (a b c : Fin 3)
    (hca : c ≠ a) (hcb : c ≠ b) (hab : a ≠ b) :
    Erdos23ThreeColOptHalfNS.cls col a ∪ Erdos23ThreeColOptHalfNS.cls col b ∪
      Erdos23ThreeColOptHalfNS.cls col c = univ := by
  ext x
  simp only [Erdos23ThreeColOptHalfNS.cls, Finset.mem_union, Finset.mem_filter,
    Finset.mem_univ, true_and, iff_true]
  rcases Erdos23ThreeColOptHalfNS.fin3_exhaust c (col x) with h | h | h
  · right; exact h
  · rcases Erdos23ThreeColOptHalfNS.fin3_exhaust c a with ha | ha | ha
    · exact absurd ha.symm hca
    · left; left; exact h.trans ha.symm
    · rcases Erdos23ThreeColOptHalfNS.fin3_exhaust c b with hb | hb | hb
      · exact absurd hb.symm hcb
      · left; right; exact h.trans hb.symm
      · exfalso; exact hab (ha.trans hb.symm)
  · rcases Erdos23ThreeColOptHalfNS.fin3_exhaust c a with ha | ha | ha
    · exact absurd ha.symm hca
    · rcases Erdos23ThreeColOptHalfNS.fin3_exhaust c b with hb | hb | hb
      · exact absurd hb.symm hcb
      · exfalso; exact hab (ha.trans hb.symm)
      · left; right; exact h.trans hb.symm
    · left; left; exact h.trans ha.symm

lemma leaf3_hdisj_to_optHalfNS {V : Type} [Fintype V] (G : SimpleGraph V) (n : ℕ)
    (hdisj : ∀ W1 W2 : Finset V, Disjoint W1 W2 → ∀ b1 b2 : V → Bool,
      (∀ x ∈ W1, ∀ y ∈ W1, G.Adj x y → b1 x ≠ b1 y) →
      (∀ x ∈ W2, ∀ y ∈ W2, G.Adj x y → b2 x ≠ b2 y) →
      2 * n ^ 2 + 1 + (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ W1)).card +
        (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ W2)).card < G.edgeFinset.card) :
    Erdos23ThreeColOptHalfNS.disjointBipartiteBound G n := hdisj

lemma leaf3_hdisj_to_sd {V : Type} [Fintype V] (G : SimpleGraph V) (n : ℕ)
    (hdisj : ∀ W1 W2 : Finset V, Disjoint W1 W2 → ∀ b1 b2 : V → Bool,
      (∀ x ∈ W1, ∀ y ∈ W1, G.Adj x y → b1 x ≠ b1 y) →
      (∀ x ∈ W2, ∀ y ∈ W2, G.Adj x y → b2 x ≠ b2 y) →
      2 * n ^ 2 + 1 + (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ W1)).card +
        (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ W2)).card < G.edgeFinset.card) :
    Erdos23ThreeColSD.disjointBipartiteBound G n := hdisj

/-- Convert `H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ n^2`
    into Leaf 3 `H1`'s exact monochromatic-edge cut conclusion. -/
theorem isBipartite_to_leaf3_cut {V : Type} [Fintype V] {G : SimpleGraph V} {n : ℕ}
    (h : ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ n ^ 2) :
    ∃ S : Finset V,
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card ≤ n ^ 2 := by
  rcases h with ⟨H, hHL, ⟨col2⟩, hcut⟩
  let S : Finset V := Finset.univ.filter (fun v => col2 v = 0)
  refine ⟨S, le_trans (Finset.card_le_card ?_) hcut⟩
  intro e he
  induction e using Sym2.ind with | _ u v =>
  simp only [Finset.mem_sdiff, Finset.mem_filter, mem_edgeFinset, mem_edgeSet] at he ⊢
  refine ⟨he.1, ?_⟩
  intro hHad
  have heq : u ∈ S ↔ v ∈ S := he.2 u (Sym2.mem_mk_left u v) v (Sym2.mem_mk_right u v)
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at heq
  have hne : col2 u ≠ col2 v := col2.valid hHad
  by_cases hu : col2 u = 0
  · exact hne (hu.trans (heq.1 hu).symm)
  · have hv : col2 v ≠ 0 := fun hv0 => hu (heq.2 hv0)
    have hu1 : col2 u = 1 := Fin.ext (by have := (col2 u).isLt; have := Fin.val_ne_of_ne hu; omega)
    have hv1 : col2 v = 1 := Fin.ext (by have := (col2 v).isLt; have := Fin.val_ne_of_ne hv; omega)
    exact hne (hu1.trans hv1.symm)

lemma card_pos_and_m_pos_of_hlo {n m : ℕ} {V : Type} [Fintype V]
    (G : SimpleGraph V) (col : V → Fin 3)
    (hsz : ∀ i : Fin 3, ((univ : Finset V).filter (fun v => col v = i)).card = m)
    (hlo : 3 * n ^ 2 + 2 < G.edgeFinset.card) :
    0 < G.edgeFinset.card ∧ 0 < m := by
  have hE_pos : 0 < G.edgeFinset.card := by omega
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_zero : m = 0 := by omega
    have hV0 : Fintype.card V = 0 := by
      have h3m := Erdos23ThreeColLowImb.card_V_eq_3m col hsz
      omega
    have hempty : IsEmpty V := Fintype.card_eq_zero_iff.1 hV0
    have hE0 : G.edgeFinset = ∅ := by
      ext e
      induction e using Sym2.ind with | _ u v =>
      exact (hempty.false u).elim
    simp [hE0] at hlo
  exact ⟨hE_pos, hm_pos⟩

theorem ns_avg_bipartite_le {n m : ℕ} {V : Type} [Fintype V]
    (G : SimpleGraph V) (hG : G.CliqueFree 3) (col : V → Fin 3)
    (hcol : ∀ x y, G.Adj x y → col x ≠ col y)
    (hm_pos : 0 < m)
    (hsz : ∀ i : Fin 3, (Erdos23ThreeColOptHalfNS.cls col i).card = m)
    (havg : ∑ c : Fin 3, ∑ v ∈ Erdos23ThreeColOptHalfNS.cls col c,
        Erdos23ThreeColLowImb.nsVal G
          (Erdos23ThreeColOptHalfNS.cls col (c + 1))
          (Erdos23ThreeColOptHalfNS.cls col (c + 2))
          (Erdos23ThreeColOptHalfNS.cls col c) v ≤ 3 * m * n ^ 2) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ n ^ 2 := by
  by_contra hfail
  push Not at hfail
  have hpt : ∀ c : Fin 3, ∀ v ∈ Erdos23ThreeColOptHalfNS.cls col c,
      n ^ 2 + 1 ≤ Erdos23ThreeColLowImb.nsVal G
        (Erdos23ThreeColOptHalfNS.cls col (c + 1))
        (Erdos23ThreeColOptHalfNS.cls col (c + 2))
        (Erdos23ThreeColOptHalfNS.cls col c) v := by
    intro c v _
    obtain ⟨H, hle, hbip, hns⟩ := Erdos23ThreeColLowImb.ns_bipartite_le G hG
      (Erdos23ThreeColOptHalfNS.cls col (c + 1))
      (Erdos23ThreeColOptHalfNS.cls col (c + 2))
      (Erdos23ThreeColOptHalfNS.cls col c)
      (Erdos23ThreeColOptHalfNS.cls_disjoint col (Erdos23ThreeColOptHalfNS.fin3_distinct c).2.2)
      (Erdos23ThreeColOptHalfNS.cls_disjoint col (Erdos23ThreeColOptHalfNS.fin3_distinct c).1).symm
      (Erdos23ThreeColOptHalfNS.cls_disjoint col (Erdos23ThreeColOptHalfNS.fin3_distinct c).2.1).symm
      (by
        rw [← Erdos23ThreeColOptHalfNS.cls_union col c]
        ext x; simp only [Finset.mem_union]; tauto)
      (Erdos23ThreeColOptHalfNS.cls_indep hcol (c + 1))
      (Erdos23ThreeColOptHalfNS.cls_indep hcol (c + 2))
      (Erdos23ThreeColOptHalfNS.cls_indep hcol c) v
    have hlt := hfail H hle hbip
    omega
  have hsum := Finset.sum_le_sum fun c (_ : c ∈ (univ : Finset (Fin 3))) =>
    Finset.sum_le_sum fun v hv => hpt c v hv
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hsz, smul_eq_mul] at hsum
  have hlt : 3 * m * n ^ 2 + 3 * m ≤ 3 * m * n ^ 2 := by
    calc 3 * m * n ^ 2 + 3 * m = 3 * (m * (n ^ 2 + 1)) := by ring
      _ ≤ ∑ c : Fin 3, ∑ v ∈ Erdos23ThreeColOptHalfNS.cls col c,
            Erdos23ThreeColLowImb.nsVal G
              (Erdos23ThreeColOptHalfNS.cls col (c + 1))
              (Erdos23ThreeColOptHalfNS.cls col (c + 2))
              (Erdos23ThreeColOptHalfNS.cls col c) v := hsum
      _ ≤ 3 * m * n ^ 2 := havg
  omega

theorem same_col_nonedge_ns_pair_avg_bipartite_le {n m : ℕ} {V : Type} [Fintype V]
    (G : SimpleGraph V) (hG : G.CliqueFree 3) (col : V → Fin 3)
    (hcol : ∀ x y, G.Adj x y → col x ≠ col y)
    (hm_pos : 0 < m)
    (hsz : ∀ i : Fin 3, (Erdos23ThreeColOptHalfNS.cls col i).card = m)
    (c : Fin 3)
    (havg : ∑ u ∈ Erdos23ThreeColOptHalfNS.cls col c,
        ∑ v ∈ Erdos23ThreeColOptHalfNS.cls col c,
          min (Erdos23ThreeColOptHalfNS.sameColNonEdgeNS0 G col c u v)
              (Erdos23ThreeColOptHalfNS.sameColNonEdgeNS1 G col c u v) ≤ m ^ 2 * n ^ 2) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ n ^ 2 := by
  by_contra hfail
  push Not at hfail
  have hpt : ∀ u ∈ Erdos23ThreeColOptHalfNS.cls col c,
      ∀ v ∈ Erdos23ThreeColOptHalfNS.cls col c,
        n ^ 2 + 1 ≤
          min (Erdos23ThreeColOptHalfNS.sameColNonEdgeNS0 G col c u v)
              (Erdos23ThreeColOptHalfNS.sameColNonEdgeNS1 G col c u v) := by
    intro u hu v hv
    obtain ⟨H0, hle0, hbip0, hc0⟩ :=
      Erdos23ThreeColOptHalfNS.same_col_nonedge_ns0_bipartite_le G hG col hcol hu hv
    obtain ⟨H1, hle1, hbip1, hc1⟩ :=
      Erdos23ThreeColOptHalfNS.same_col_nonedge_ns1_bipartite_le G hG col hcol hu hv
    have h0 := hfail H0 hle0 hbip0
    have h1 := hfail H1 hle1 hbip1
    omega
  have hsum := Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => hpt u hu v hv
  simp only [Finset.sum_const, hsz, smul_eq_mul] at hsum
  have hm2 : 0 < m * m := Nat.mul_pos hm_pos hm_pos
  have hlt : m ^ 2 * n ^ 2 + m * m ≤ m ^ 2 * n ^ 2 := by
    calc m ^ 2 * n ^ 2 + m * m = m * (m * (n ^ 2 + 1)) := by ring
      _ ≤ ∑ u ∈ Erdos23ThreeColOptHalfNS.cls col c,
            ∑ v ∈ Erdos23ThreeColOptHalfNS.cls col c,
              min (Erdos23ThreeColOptHalfNS.sameColNonEdgeNS0 G col c u v)
                  (Erdos23ThreeColOptHalfNS.sameColNonEdgeNS1 G col c u v) := hsum
      _ ≤ m ^ 2 * n ^ 2 := havg
  omega

/-- Combined open residual predicate for balanced 3-colorable graphs in Leaf 3.
    Every clause here is simultaneously satisfied by any putative balanced
    3-colorable Leaf-3 counterexample (`balanced_3col_leaf3_counterexample_in_residual`). -/
def BalancedLeaf3OpenResidual {V : Type} [Fintype V]
    (G : SimpleGraph V) (n m : ℕ) (col : V → Fin 3) : Prop :=
  let C := Erdos23ThreeColOptHalfNS.cls col
  let E := G.edgeFinset.card
  let I : ℤ := ∑ x : V,
    ((Erdos23ThreeColOptHalfNS.d1 G col x : ℤ) - (Erdos23ThreeColOptHalfNS.d2 G col x : ℤ)) ^ 2
  let J : ℤ := ∑ x : V,
    ((Erdos23ThreeColOptHalfNS.d1 G col x : ℤ) + (Erdos23ThreeColOptHalfNS.d2 G col x : ℤ)) *
      (Int.natAbs ((Erdos23ThreeColOptHalfNS.d1 G col x : ℤ) -
        (Erdos23ThreeColOptHalfNS.d2 G col x : ℤ)) : ℤ)
  let s : ℚ := (E : ℚ) / (3 * (m : ℚ) ^ 2)
  let iota : ℚ := (I : ℚ) / (m : ℚ) ^ 3
  (0 : ℤ) < I ∧
  ¬ (iota ≤ (-30000 * s ^ 2 + 35703 * s - 8943) / 125000 + 6 * s / (25 * (m : ℚ) ^ 2) ∨
     iota ≤ (-7500 * s ^ 2 + 11673 * s - 3333) / 14375 + 6 * s / ((23 / 2) * (m : ℚ) ^ 2) ∨
     iota ≤ (-300 * s ^ 2 + 921 * s - 339) / 350 + 6 * s / (7 * (m : ℚ) ^ 2)) ∧
  (3 * n ^ 2 + 3 ≤ E ∧
   ∑ x : V, Int.natAbs ((Erdos23ThreeColOptHalfNS.d1 G col x : ℤ) -
     Erdos23ThreeColOptHalfNS.d2 G col x) ≤ 2 * (E - 3 * n ^ 2 - 3)) ∧
  (∀ c : Fin 3, n ^ 2 < Erdos23ThreeColOptHalfNS.threeChoiceCut G col c) ∧
  (∀ c a b : Fin 3, c ≠ a → c ≠ b → a ≠ b →
    ∀ T ⊆ C b, n ^ 2 < Erdos23ThreeColOptHalfNS.fixedClassCutCost G col c a b T) ∧
  I + J + 2 * Erdos23ThreeColOptHalfNS.optHalfNS_phi_jensen G col m ≤
    4 * (m : ℤ) * ((E : ℤ) - 3 * (n : ℤ) ^ 2 - 3) ∧
  I + J + 2 * Erdos23ThreeColOptHalfNS.optHalfNS_phi G col ≤
    4 * (m : ℤ) * ((E : ℤ) - 3 * (n : ℤ) ^ 2 - 3) ∧
  I + J + 12 * (m : ℤ) * (n : ℤ) ^ 2 + 12 * (m : ℤ) ≤ 4 * (m : ℤ) * (E : ℤ) ∧
  3 * m * n ^ 2 <
    ∑ c : Fin 3, ∑ v ∈ C c, Erdos23ThreeColLowImb.nsVal G (C (c + 1)) (C (c + 2)) (C c) v ∧
  (∀ c : Fin 3, m ^ 2 * n ^ 2 <
    ∑ u ∈ C c, ∑ v ∈ C c,
      min (Erdos23ThreeColOptHalfNS.sameColNonEdgeNS0 G col c u v)
          (Erdos23ThreeColOptHalfNS.sameColNonEdgeNS1 G col c u v)) ∧
  (∀ c : Fin 3,
    (∑ p ∈ ((Erdos23ThreeColSD.cls col (c + 1)) ×ˢ (Erdos23ThreeColSD.cls col (c + 2))).filter
        (fun p => G.Adj p.1 p.2),
      ((Erdos23ThreeColSD.degIn G (Erdos23ThreeColSD.cls col c) p.1 +
        Erdos23ThreeColSD.degIn G (Erdos23ThreeColSD.cls col c) p.2) ^ 2 +
       (m - (Erdos23ThreeColSD.degIn G (Erdos23ThreeColSD.cls col c) p.1 +
        Erdos23ThreeColSD.degIn G (Erdos23ThreeColSD.cls col c) p.2)) ^ 2)) +
    (∑ u ∈ Erdos23ThreeColSD.cls col c, ∑ v ∈ Erdos23ThreeColSD.cls col c,
      ∑ z ∈ Erdos23ThreeColSD.sdRem G u v ∩ Erdos23ThreeColSD.cls col c,
        Erdos23ThreeColSD.sdGreedyGain G col u v c z) ≤ m ^ 2 * (E - (2 * n ^ 2 + 2))) ∧
  (∀ c : Fin 3, ∀ t : ℕ,
    let S0 := Erdos23ThreeColOptHalfNS.threshSet G col c m t
    let A' := C (c + 1) \ S0
    let B' := C (c + 2) \ S0
    2 * n ^ 2 + 1 + Erdos23ThreeColOptHalfNS.edgeCountBetween G A' B' +
      ∑ z ∈ C c, Erdos23ThreeColOptHalfNS.reassignGain G S0 A' B' z < E) ∧
  (∀ c : Fin 3, ∀ u : V,
    let S0 := Erdos23ThreeColOptHalfNS.optSingleNbhdSet G col c u
    let A' := C (c + 1) \ S0
    let B' := C (c + 2) \ S0
    2 * n ^ 2 + 1 + Erdos23ThreeColOptHalfNS.edgeCountBetween G A' B' +
      ∑ z ∈ C c, Erdos23ThreeColOptHalfNS.reassignGain G S0 A' B' z < E)

/-- Any balanced 3-colorable Leaf-3 graph without an `≤ n^2` bipartite cut lies inside
    `BalancedLeaf3OpenResidual`. -/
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
    (hsz : ∀ i : Fin 3, ((univ : Finset V).filter (fun v => col v = i)).card = m)
    (hnocut : ¬ ∃ S : Finset V,
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card ≤ n ^ 2) :
    BalancedLeaf3OpenResidual G n m col := by
  obtain ⟨hE_pos, hm_pos⟩ := card_pos_and_m_pos_of_hlo G col hsz hlo
  have hfail : ∀ H : SimpleGraph V, H ≤ G → H.IsBipartite → n ^ 2 < (G.edgeFinset \ H.edgeFinset).card := by
    intro H hHL hbip
    by_contra hle
    exact hnocut (isBipartite_to_leaf3_cut ⟨H, hHL, hbip, by omega⟩)
  have hblocks_opt := leaf3_hdisj_to_optHalfNS G n hdisj
  have hblocks_sd := leaf3_hdisj_to_sd G n hdisj
  have hsz_opt : ∀ i : Fin 3, (Erdos23ThreeColOptHalfNS.cls col i).card = m := hsz
  have hsz_low : ∀ i : Fin 3, (Erdos23ThreeColLowImb.cls col i).card = m := hsz
  have hsz_sd : ∀ i : Fin 3, (Erdos23ThreeColSD.cls col i).card = m := hsz
  -- 1. Positive imbalance
  have h1_pos : (0 : ℤ) < ∑ x : V,
      ((Erdos23ThreeColOptHalfNS.d1 G col x : ℤ) - (Erdos23ThreeColOptHalfNS.d2 G col x : ℤ)) ^ 2 := by
    have hnonneg : (0 : ℤ) ≤ ∑ x : V,
        ((Erdos23ThreeColOptHalfNS.d1 G col x : ℤ) - (Erdos23ThreeColOptHalfNS.d2 G col x : ℤ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    rcases lt_or_eq_of_le hnonneg with hlt | heq
    · exact hlt
    · exfalso
      have hbal : ∀ x : V,
          ((univ : Finset V).filter (fun y => col y = col x + 1 ∧ G.Adj x y)).card =
          ((univ : Finset V).filter (fun y => col y = col x + 2 ∧ G.Adj x y)).card := by
        intro x
        have hx0 := Finset.sum_eq_zero_iff_of_nonneg (fun y _ => sq_nonneg
          ((Erdos23ThreeColOptHalfNS.d1 G col y : ℤ) - (Erdos23ThreeColOptHalfNS.d2 G col y : ℤ))) |>.1 heq.symm x (Finset.mem_univ x)
        have hsq0 : (Erdos23ThreeColOptHalfNS.d1 G col x : ℤ) -
            (Erdos23ThreeColOptHalfNS.d2 G col x : ℤ) = 0 := sq_eq_zero_iff.1 hx0
        have hd1eq : ((univ : Finset V).filter (fun y => col y = col x + 1 ∧ G.Adj x y)).card =
            Erdos23ThreeColOptHalfNS.d1 G col x := by
          unfold Erdos23ThreeColOptHalfNS.d1 Erdos23ThreeColOptHalfNS.cls
          congr 1; ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hd2eq : ((univ : Finset V).filter (fun y => col y = col x + 2 ∧ G.Adj x y)).card =
            Erdos23ThreeColOptHalfNS.d2 G col x := by
          unfold Erdos23ThreeColOptHalfNS.d2 Erdos23ThreeColOptHalfNS.cls
          congr 1; ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      obtain ⟨H, hHL, hbip, hcut⟩ :=
        Erdos23ThreeColLowImb.erdos23_of_3col_balanced_zero_imbalance hcard G hG col hcol hsz hbal
      exact absurd hcut (not_le_of_gt (hfail H hHL hbip))
  -- 2. Cert1..3 envelope fails
  have h2_env : ¬ (let I : ℚ := (∑ x : V, ((Erdos23ThreeColOptHalfNS.d1 G col x : ℤ) -
        (Erdos23ThreeColOptHalfNS.d2 G col x : ℤ)) ^ 2 : ℤ)
      let s : ℚ := (G.edgeFinset.card : ℚ) / (3 * (m : ℚ) ^ 2)
      let iota : ℚ := I / (m : ℚ) ^ 3
      iota ≤ (-30000 * s ^ 2 + 35703 * s - 8943) / 125000 + 6 * s / (25 * (m : ℚ) ^ 2) ∨
      iota ≤ (-7500 * s ^ 2 + 11673 * s - 3333) / 14375 + 6 * s / ((23 / 2) * (m : ℚ) ^ 2) ∨
      iota ≤ (-300 * s ^ 2 + 921 * s - 339) / 350 + 6 * s / (7 * (m : ℚ) ^ 2)) := by
    intro hcov
    have hI_Q : (∑ x : V, ((Erdos23ThreeColLowImb.d1 G col x : ℚ) -
        (Erdos23ThreeColLowImb.d2 G col x : ℚ)) ^ 2) =
        ((∑ x : V, ((Erdos23ThreeColOptHalfNS.d1 G col x : ℤ) -
          (Erdos23ThreeColOptHalfNS.d2 G col x : ℤ)) ^ 2 : ℤ) : ℚ) := by
      push_cast; rfl
    have hcov' :
        (∑ x : V, ((Erdos23ThreeColLowImb.d1 G col x : ℚ) -
          (Erdos23ThreeColLowImb.d2 G col x : ℚ)) ^ 2) / (m : ℚ) ^ 3 ≤
          (-30000 * ((G.edgeFinset.card : ℚ) / (3 * (m : ℚ) ^ 2)) ^ 2 +
            35703 * ((G.edgeFinset.card : ℚ) / (3 * (m : ℚ) ^ 2)) - 8943) / 125000 +
            6 * ((G.edgeFinset.card : ℚ) / (3 * (m : ℚ) ^ 2)) / (25 * (m : ℚ) ^ 2) ∨
        (∑ x : V, ((Erdos23ThreeColLowImb.d1 G col x : ℚ) -
          (Erdos23ThreeColLowImb.d2 G col x : ℚ)) ^ 2) / (m : ℚ) ^ 3 ≤
          (-7500 * ((G.edgeFinset.card : ℚ) / (3 * (m : ℚ) ^ 2)) ^ 2 +
            11673 * ((G.edgeFinset.card : ℚ) / (3 * (m : ℚ) ^ 2)) - 3333) / 14375 +
            6 * ((G.edgeFinset.card : ℚ) / (3 * (m : ℚ) ^ 2)) / ((23 / 2) * (m : ℚ) ^ 2) ∨
        (∑ x : V, ((Erdos23ThreeColLowImb.d1 G col x : ℚ) -
          (Erdos23ThreeColLowImb.d2 G col x : ℚ)) ^ 2) / (m : ℚ) ^ 3 ≤
          (-300 * ((G.edgeFinset.card : ℚ) / (3 * (m : ℚ) ^ 2)) ^ 2 +
            921 * ((G.edgeFinset.card : ℚ) / (3 * (m : ℚ) ^ 2)) - 339) / 350 +
            6 * ((G.edgeFinset.card : ℚ) / (3 * (m : ℚ) ^ 2)) / (7 * (m : ℚ) ^ 2) := by
      simpa only [hI_Q] using hcov
    obtain ⟨H, hHL, hbip, hcut⟩ :=
      Erdos23ThreeColLowImb.erdos23_of_3col_balanced_low_imbalance_envelope
        hcard G hG col hcol hsz hE_pos hm_pos hcov'
    exact absurd hcut (not_le_of_gt (hfail H hHL hbip))
  -- 3. 3choice L1 and per-class cuts fail
  have h3_l1 := Erdos23ThreeColOptHalfNS.three_choice_L1_bound G col hcol hfail
  have h3_cuts : ∀ c : Fin 3, n ^ 2 < Erdos23ThreeColOptHalfNS.threeChoiceCut G col c := by
    intro c
    obtain ⟨H, hHL, hbip, hcut⟩ :=
      Erdos23ThreeColOptHalfNS.three_choice_cut_bipartite_le G col hcol c
    exact lt_of_lt_of_le (hfail H hHL hbip) hcut
  -- 4. All cuts keeping a color class together fail
  have hfixed : ∀ c a b : Fin 3, c ≠ a → c ≠ b → a ≠ b →
      ∀ T ⊆ Erdos23ThreeColOptHalfNS.cls col b,
        n ^ 2 < Erdos23ThreeColOptHalfNS.fixedClassCutCost G col c a b T := by
    intro c a b hca hcb hab T hT
    obtain ⟨H, hHL, hbip, hcost⟩ :=
      Erdos23ThreeColOptHalfNS.fixed_class_cut_bipartite_le G col hcol c a b hca hcb hab
        T hT (univ_cls_three col a b c hca hcb hab)
    exact lt_of_lt_of_le (hfail H hHL hbip) hcost
  -- 5. OptHalfNS_J and OptHalfNS fail
  have h5_optJ :
      ((∑ x : V, ((Erdos23ThreeColOptHalfNS.d1 G col x : ℤ) -
        (Erdos23ThreeColOptHalfNS.d2 G col x : ℤ)) ^ 2) +
       (∑ x : V, ((Erdos23ThreeColOptHalfNS.d1 G col x : ℤ) +
        (Erdos23ThreeColOptHalfNS.d2 G col x : ℤ)) *
          (Int.natAbs ((Erdos23ThreeColOptHalfNS.d1 G col x : ℤ) -
            (Erdos23ThreeColOptHalfNS.d2 G col x : ℤ)) : ℤ))) +
        2 * Erdos23ThreeColOptHalfNS.optHalfNS_phi_jensen G col m ≤
        4 * (m : ℤ) * ((G.edgeFinset.card : ℤ) - 3 * (n : ℤ) ^ 2 - 3) := by
    by_contra hlt
    push Not at hlt
    obtain ⟨H, hHL, hbip, hcut⟩ :=
      Erdos23ThreeColOptHalfNS.erdos23_of_3col_balanced_optHalfNS_jensen
        G col hcol hm_pos hsz_opt hlt
    exact absurd hcut (not_le_of_gt (hfail H hHL hbip))
  have h5_opt :
      ((∑ x : V, ((Erdos23ThreeColOptHalfNS.d1 G col x : ℤ) -
        (Erdos23ThreeColOptHalfNS.d2 G col x : ℤ)) ^ 2) +
       (∑ x : V, ((Erdos23ThreeColOptHalfNS.d1 G col x : ℤ) +
        (Erdos23ThreeColOptHalfNS.d2 G col x : ℤ)) *
          (Int.natAbs ((Erdos23ThreeColOptHalfNS.d1 G col x : ℤ) -
            (Erdos23ThreeColOptHalfNS.d2 G col x : ℤ)) : ℤ))) +
        2 * Erdos23ThreeColOptHalfNS.optHalfNS_phi G col ≤
        4 * (m : ℤ) * ((G.edgeFinset.card : ℤ) - 3 * (n : ℤ) ^ 2 - 3) := by
    by_contra hlt
    push Not at hlt
    obtain ⟨H, hHL, hbip, hcut⟩ :=
      Erdos23ThreeColOptHalfNS.erdos23_of_3col_balanced_optHalfNS
        G col hcol hm_pos hsz_opt hlt
    exact absurd hcut (not_le_of_gt (hfail H hHL hbip))
  -- 6. hdisj I + J cap
  have h6_ij := Erdos23ThreeColOptHalfNS.balanced_leaf3_I_plus_J_bound
    G n hG col hcol hblocks_opt m hsz_opt
  -- 7. NS_avg > n^2
  have h7_ns : 3 * m * n ^ 2 <
      ∑ c : Fin 3, ∑ v ∈ Erdos23ThreeColOptHalfNS.cls col c,
        Erdos23ThreeColLowImb.nsVal G
          (Erdos23ThreeColOptHalfNS.cls col (c + 1))
          (Erdos23ThreeColOptHalfNS.cls col (c + 2))
          (Erdos23ThreeColOptHalfNS.cls col c) v := by
    by_contra hle
    push Not at hle
    obtain ⟨H, hHL, hbip, hcut⟩ := ns_avg_bipartite_le G hG col hcol hm_pos hsz_opt hle
    exact absurd hcut (not_le_of_gt (hfail H hHL hbip))
  -- 8. Same-color non-edge NS pair average > n^2
  have h8_scpa : ∀ c : Fin 3, m ^ 2 * n ^ 2 <
      ∑ u ∈ Erdos23ThreeColOptHalfNS.cls col c,
        ∑ v ∈ Erdos23ThreeColOptHalfNS.cls col c,
          min (Erdos23ThreeColOptHalfNS.sameColNonEdgeNS0 G col c u v)
              (Erdos23ThreeColOptHalfNS.sameColNonEdgeNS1 G col c u v) := by
    intro c
    by_contra hle
    push Not at hle
    obtain ⟨H, hHL, hbip, hcut⟩ :=
      same_col_nonedge_ns_pair_avg_bipartite_le G hG col hcol hm_pos hsz_opt c hle
    exact absurd hcut (not_le_of_gt (hfail H hHL hbip))
  -- 9. Same-color SD moment + attachments <= cap
  have h9_sd : ∀ c : Fin 3,
      (∑ p ∈ ((Erdos23ThreeColSD.cls col (c + 1)) ×ˢ (Erdos23ThreeColSD.cls col (c + 2))).filter
          (fun p => G.Adj p.1 p.2),
        ((Erdos23ThreeColSD.degIn G (Erdos23ThreeColSD.cls col c) p.1 +
          Erdos23ThreeColSD.degIn G (Erdos23ThreeColSD.cls col c) p.2) ^ 2 +
         (m - (Erdos23ThreeColSD.degIn G (Erdos23ThreeColSD.cls col c) p.1 +
          Erdos23ThreeColSD.degIn G (Erdos23ThreeColSD.cls col c) p.2)) ^ 2)) +
      (∑ u ∈ Erdos23ThreeColSD.cls col c, ∑ v ∈ Erdos23ThreeColSD.cls col c,
        ∑ z ∈ Erdos23ThreeColSD.sdRem G u v ∩ Erdos23ThreeColSD.cls col c,
          Erdos23ThreeColSD.sdGreedyGain G col u v c z) ≤
        m ^ 2 * (G.edgeFinset.card - (2 * n ^ 2 + 2)) := by
    intro c
    have hmom := Erdos23ThreeColSD.sd_same_color_subset_moment_with_attachments_le_cap
      G n hG col hcol hblocks_sd c (Erdos23ThreeColSD.cls col c) Finset.Subset.rfl
    dsimp only at hmom
    rw [hsz_sd c] at hmom
    exact hmom
  -- 10. ThreshBlk + ReassignC and OptSingleNbhd + ReassignC
  have h10_thresh : ∀ c : Fin 3, ∀ t : ℕ,
      let S0 := Erdos23ThreeColOptHalfNS.threshSet G col c m t
      let A' := Erdos23ThreeColOptHalfNS.cls col (c + 1) \ S0
      let B' := Erdos23ThreeColOptHalfNS.cls col (c + 2) \ S0
      2 * n ^ 2 + 1 + Erdos23ThreeColOptHalfNS.edgeCountBetween G A' B' +
        ∑ z ∈ Erdos23ThreeColOptHalfNS.cls col c,
          Erdos23ThreeColOptHalfNS.reassignGain G S0 A' B' z < G.edgeFinset.card :=
    fun c t => Erdos23ThreeColOptHalfNS.thresh_block_reassign_bound
      G n hG col hcol hblocks_opt c m (hsz_opt c) t
  have h10_opt : ∀ c : Fin 3, ∀ u : V,
      let S0 := Erdos23ThreeColOptHalfNS.optSingleNbhdSet G col c u
      let A' := Erdos23ThreeColOptHalfNS.cls col (c + 1) \ S0
      let B' := Erdos23ThreeColOptHalfNS.cls col (c + 2) \ S0
      2 * n ^ 2 + 1 + Erdos23ThreeColOptHalfNS.edgeCountBetween G A' B' +
        ∑ z ∈ Erdos23ThreeColOptHalfNS.cls col c,
          Erdos23ThreeColOptHalfNS.reassignGain G S0 A' B' z < G.edgeFinset.card :=
    fun c u => Erdos23ThreeColOptHalfNS.opt_single_nbhd_reassign_bound
      G n hG col hcol hblocks_opt c u
  exact ⟨h1_pos, h2_env, h3_l1, h3_cuts, hfixed, h5_optJ, h5_opt,
    h6_ij, h7_ns, h8_scpa, h9_sd, h10_thresh, h10_opt⟩

/-- Balanced 3-colorable Leaf 3 `H1` reduction: outside `BalancedLeaf3OpenResidual`,
    every balanced 3-colorable graph satisfying Leaf 3's hypotheses yields an `≤ n^2` cut. -/
theorem balanced_3col_leaf3_H1_reduction
    (n m : ℕ) (V : Type) [Fintype V] (hcard : Fintype.card V = 5 * n)
    (G : SimpleGraph V) (hG : G.CliqueFree 3)
    (_hmax : ∀ L : SimpleGraph V, G ≤ L → L.CliqueFree 3 → L = G)
    (hlo : 3 * n ^ 2 + 2 < G.edgeFinset.card) (_hhi : G.edgeFinset.card < 4 * n ^ 2)
    (_hI : ∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) → I.card < 3 * n)
    (_hmin : ∃ v : V, 8 * G.degree v ≤ 15 * n)
    (_hdiam : ∀ u v : V, u ≠ v → ¬ G.Adj u v → ∃ w : V, G.Adj u w ∧ G.Adj v w)
    (_hnbr : ∀ v : V, n ^ 2 + ∑ u ∈ G.neighborFinset v, G.degree u < G.edgeFinset.card)
    (_hadj : ∀ u v : V, G.Adj u v →
      5 * n ^ 2 + 5 + ∑ a ∈ G.neighborFinset u, G.degree a +
        ∑ b ∈ G.neighborFinset v, G.degree b ≤ 3 * G.edgeFinset.card)
    (hdisj : ∀ W1 W2 : Finset V, Disjoint W1 W2 → ∀ b1 b2 : V → Bool,
      (∀ x ∈ W1, ∀ y ∈ W1, G.Adj x y → b1 x ≠ b1 y) →
      (∀ x ∈ W2, ∀ y ∈ W2, G.Adj x y → b2 x ≠ b2 y) →
      2 * n ^ 2 + 1 + (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ W1)).card +
        (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ W2)).card < G.edgeFinset.card)
    (_hC5 : ∃ a b c d e : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a)
    (_hmap : ¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x)
    (col : V → Fin 3) (hcol : ∀ x y, G.Adj x y → col x ≠ col y)
    (hsz : ∀ i : Fin 3, ((univ : Finset V).filter (fun v => col v = i)).card = m)
    (hout : ¬ BalancedLeaf3OpenResidual G n m col) :
    ∃ S : Finset V,
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card ≤ n ^ 2 := by
  by_contra hno
  exact hout (balanced_3col_leaf3_counterexample_in_residual
    n m V hcard G hG hlo hdisj col hcol hsz hno)

/-- Bridge connecting any `BalancedLeaf3OpenResidual → False` theorem directly into
    Leaf 3 `H1` for balanced 3-colorable graphs. -/
theorem leaf3_H1_of_balanced_3col_and_no_residual
    (hnores : ∀ (n m : ℕ) (V : Type) [Fintype V], Fintype.card V = 5 * n →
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
      (∀ i : Fin 3, ((univ : Finset V).filter (fun v => col v = i)).card = m) →
      ¬ BalancedLeaf3OpenResidual G n m col) :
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
      (∀ i : Fin 3, ((univ : Finset V).filter (fun v => col v = i)).card = m) →
      ∃ S : Finset V,
        (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card ≤ n ^ 2 := by
  intro n m V _ hcard G hG hmax hlo hhi hI hmin hdiam hnbr hadj hdisj hC5 hmap col hcol hsz
  exact balanced_3col_leaf3_H1_reduction n m V hcard G hG hmax hlo hhi hI hmin hdiam
    hnbr hadj hdisj hC5 hmap col hcol hsz
    (hnores n m V hcard G hG hmax hlo hhi hI hmin hdiam hnbr hadj hdisj hC5 hmap col hcol hsz)

end

end Erdos23ThreeColBalancedMaster

#print axioms Erdos23ThreeColOptHalfNS.same_color_pair_min_add_overlap_le
#print axioms Erdos23ThreeColSD.same_color_pair_min_le_of_sd_over_cap
#print axioms Erdos23ThreeColBalancedMaster.isBipartite_to_leaf3_cut
#print axioms Erdos23ThreeColBalancedMaster.ns_avg_bipartite_le
#print axioms Erdos23ThreeColBalancedMaster.same_col_nonedge_ns_pair_avg_bipartite_le
#print axioms Erdos23ThreeColBalancedMaster.balanced_3col_leaf3_counterexample_in_residual
#print axioms Erdos23ThreeColBalancedMaster.balanced_3col_leaf3_H1_reduction
#print axioms Erdos23ThreeColBalancedMaster.leaf3_H1_of_balanced_3col_and_no_residual
