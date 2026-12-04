import OMAReductions.R_Erdos23_erdos_23_R2_H1_R1
import Mathlib.Analysis.Real.Sqrt

/-!
Structural and density reduction for the middle range of Erdős Problem 23.
Combines the 2-neighborhood cut identity with Blakley-Roy for P3 to raise the
unconditional lower density threshold from 2n^2 to 271/125 * n^2, bounds alpha(G) < 3n
via subset Mantel, extends arbitrary induced bipartite subgraphs via greedy vertex
insertion, eliminates {C3, C5}-free graphs and C5-homomorphic graphs, enforces
neighborhood-cut barriers, and splits at 3n^2 + 2 (ruling out 3-colorable graphs
up to 3n^2 + 2).
-/

namespace OMA.R_Erdos23_erdos_23_R2_H1_R1_H1_R1

open SimpleGraph Finset
open scoped Classical
open OMA.R_Erdos23_erdos_23_R2 (same_mk tri)

def H1 : Prop :=
  ∀ (n : ℕ) (V : Type) [Fintype V], Fintype.card V = 5 * n →
    ∀ (G : SimpleGraph V), G.CliqueFree 3 →
      (∀ L : SimpleGraph V, G ≤ L → L.CliqueFree 3 → L = G) →
      271 * n ^ 2 < 125 * G.edgeFinset.card → G.edgeFinset.card ≤ 3 * n ^ 2 + 2 →
      (∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) → I.card < 3 * n) →
      (∀ v : V, n ^ 2 + ∑ u ∈ G.neighborFinset v, G.degree u < G.edgeFinset.card) →
      (∀ u v : V, G.Adj u v →
        5 * n ^ 2 + 5 + ∑ a ∈ G.neighborFinset u, G.degree a + ∑ b ∈ G.neighborFinset v, G.degree b ≤
          3 * G.edgeFinset.card) →
      (∀ W : Finset V, ∀ b : V → Bool, (∀ x ∈ W, ∀ y ∈ W, G.Adj x y → b x ≠ b y) →
        2 * n ^ 2 + 1 + (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ W)).card < G.edgeFinset.card) →
      (∃ a b c d e : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a) →
      (¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x) →
      (¬ ∃ c : V → Fin 3, ∀ x y, G.Adj x y → c x ≠ c y) →
      ∃ S : Finset V,
        (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card ≤ n ^ 2

def H2 : Prop :=
  ∀ (n : ℕ) (V : Type) [Fintype V], Fintype.card V = 5 * n →
    ∀ (G : SimpleGraph V), G.CliqueFree 3 →
      (∀ L : SimpleGraph V, G ≤ L → L.CliqueFree 3 → L = G) →
      3 * n ^ 2 + 2 < G.edgeFinset.card → G.edgeFinset.card < 5 * n ^ 2 →
      (∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) → I.card < 3 * n) →
      (∀ v : V, n ^ 2 + ∑ u ∈ G.neighborFinset v, G.degree u < G.edgeFinset.card) →
      (∀ u v : V, G.Adj u v →
        5 * n ^ 2 + 5 + ∑ a ∈ G.neighborFinset u, G.degree a + ∑ b ∈ G.neighborFinset v, G.degree b ≤
          3 * G.edgeFinset.card) →
      (∀ W : Finset V, ∀ b : V → Bool, (∀ x ∈ W, ∀ y ∈ W, G.Adj x y → b x ≠ b y) →
        2 * n ^ 2 + 1 + (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ W)).card < G.edgeFinset.card) →
      (∃ a b c d e : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a) →
      (¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x) →
      ∃ S : Finset V,
        (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card ≤ n ^ 2

lemma sum_adj_filter_eq_twice_card {V : Type} [Fintype V] (G : SimpleGraph V)
    (Q : V → V → Prop) (hQ : ∀ x y, Q x y → Q y x)
    (p : Sym2 V → Prop) (hp : ∀ x y, p s(x, y) ↔ Q x y) :
    (∑ x : V, ∑ y : V, if G.Adj x y ∧ Q x y then 1 else 0) =
      2 * (G.edgeFinset.filter p).card := by
  classical
  let H : SimpleGraph V :=
    { Adj := fun x y => G.Adj x y ∧ Q x y
      symm := ⟨fun _ _ h => ⟨h.1.symm, hQ _ _ h.2⟩⟩
      loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩ }
  have hdeg : ∀ x : V, H.degree x = ∑ y : V, if G.Adj x y ∧ Q x y then 1 else 0 := by
    intro x
    rw [← H.card_neighborFinset_eq_degree, H.neighborFinset_eq_filter, Finset.card_filter]
  have hedge : H.edgeFinset = G.edgeFinset.filter p := by
    ext e
    induction e using Sym2.ind with
    | h x y =>
      simp only [mem_edgeFinset, mem_edgeSet, Finset.mem_filter, hp]
      rfl
  rw [← hedge, ← H.sum_degrees_eq_twice_card_edges]
  exact Finset.sum_congr rfl fun x _ => (hdeg x).symm

lemma union_neighbor_cut_eq {V : Type} [Fintype V] (G : SimpleGraph V) (hG : G.CliqueFree 3)
    {u v : V} (huv : G.Adj u v) :
    (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e,
      (x ∈ G.neighborFinset u ∪ G.neighborFinset v ↔ y ∈ G.neighborFinset u ∪ G.neighborFinset v))).card +
      (∑ a ∈ G.neighborFinset u, G.degree a) + (∑ b ∈ G.neighborFinset v, G.degree b) =
      G.edgeFinset.card +
        2 * (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ G.neighborFinset u ∪ G.neighborFinset v)).card := by
  classical
  let A := G.neighborFinset u
  let B := G.neighborFinset v
  have hA_indep : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y := fun x hx y hy hxy =>
    tri hG ((mem_neighborFinset _ _ _).1 hx) ((mem_neighborFinset _ _ _).1 hy) hxy
  have hB_indep : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y := fun x hx y hy hxy =>
    tri hG ((mem_neighborFinset _ _ _).1 hx) ((mem_neighborFinset _ _ _).1 hy) hxy
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro w hwA hwB
    exact tri hG huv ((mem_neighborFinset _ _ _).1 hwA) ((mem_neighborFinset _ _ _).1 hwB)
  have hit_eq (S : Finset V) (hS : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) :
      (G.edgeFinset.filter (fun e => ∃ x ∈ e, x ∈ S)).card = ∑ a ∈ S, G.degree a := by
    have hbi : S.biUnion (fun a => G.incidenceFinset a) =
        G.edgeFinset.filter (fun e => ∃ x ∈ e, x ∈ S) := by
      ext e
      simp only [Finset.mem_biUnion, mem_incidenceFinset, Finset.mem_filter, mem_edgeFinset]
      constructor
      · rintro ⟨a, ha, he, hae⟩
        exact ⟨he, a, hae, ha⟩
      · rintro ⟨he, a, hae, ha⟩
        exact ⟨a, ha, he, hae⟩
    have hdisj : (S : Set V).PairwiseDisjoint (fun a => G.incidenceFinset a) := by
      intro a ha b hb hab
      rw [Function.onFun, Finset.disjoint_left]
      intro e hea heb
      rw [mem_incidenceFinset] at hea heb
      have he : e = s(a, b) := (Sym2.mem_and_mem_iff hab).1 ⟨hea.2, heb.2⟩
      have hadj : G.Adj a b := by
        have := hea.1
        rw [he] at this
        exact this
      exact hS a ha b hb hadj
    rw [← hbi, card_biUnion hdisj]
    exact Finset.sum_congr rfl fun a _ => G.card_incidenceFinset_eq_degree a
  rw [← hit_eq A hA_indep, ← hit_eq B hB_indep]
  have hpoint (e : Sym2 V) (he : e ∈ G.edgeFinset) :
      (if (∀ x ∈ e, ∀ y ∈ e, (x ∈ A ∪ B ↔ y ∈ A ∪ B)) then 1 else 0 : ℕ) +
        (if (∃ x ∈ e, x ∈ A) then 1 else 0) + (if (∃ x ∈ e, x ∈ B) then 1 else 0) =
      1 + 2 * (if (∀ x ∈ e, x ∈ A ∪ B) then 1 else 0) := by
    induction e using Sym2.ind with
    | h x y =>
      have hxy : G.Adj x y := mem_edgeFinset.1 he
      simp_rw [same_mk]
      have hx_disj : ¬ (x ∈ A ∧ x ∈ B) := fun h => Finset.disjoint_left.1 hAB_disj h.1 h.2
      have hy_disj : ¬ (y ∈ A ∧ y ∈ B) := fun h => Finset.disjoint_left.1 hAB_disj h.1 h.2
      have hAA : ¬ (x ∈ A ∧ y ∈ A) := fun h => hA_indep x h.1 y h.2 hxy
      have hBB : ¬ (x ∈ B ∧ y ∈ B) := fun h => hB_indep x h.1 y h.2 hxy
      simp only [Sym2.mem_iff, exists_eq_or_imp, exists_eq_left, forall_eq_or_imp, forall_eq,
        mem_union]
      by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;>
        by_cases hyA : y ∈ A <;> by_cases hyB : y ∈ B <;>
        simp_all
  simp only [Finset.card_filter]
  rw [Finset.card_eq_sum_ones, Finset.mul_sum]
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl hpoint

lemma blakley_roy_three {V : Type} [Fintype V] (G : SimpleGraph V) :
    (2 * G.edgeFinset.card) ^ 3 ≤
      Fintype.card V ^ 2 * ∑ u : V, ∑ v ∈ G.neighborFinset u, G.degree u * G.degree v := by
  classical
  by_cases hE0 : G.edgeFinset.card = 0
  · simp [hE0]
  have hEpos : 0 < G.edgeFinset.card := Nat.pos_of_ne_zero hE0
  let E_ord : Finset (V × V) := (univ : Finset (V × V)).filter (fun p => G.Adj p.1 p.2)
  have hE_card : E_ord.card = 2 * G.edgeFinset.card := by
    have h1 : E_ord.card = ∑ x : V, ∑ y : V, if G.Adj x y ∧ True then 1 else 0 := by
      simp only [E_ord, Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      by_cases h : G.Adj x y <;> simp [h]
    have h2 : (∑ x : V, ∑ y : V, if G.Adj x y ∧ True then 1 else 0) =
        2 * (G.edgeFinset.filter (fun _ => True)).card := by
      convert sum_adj_filter_eq_twice_card G (fun _ _ => True) (fun _ _ h => h) (fun _ => True)
        (fun _ _ => Iff.rfl)
    simpa using h1.trans h2
  have hE_sum : (∑ p ∈ E_ord, (G.degree p.1 : ℝ) * G.degree p.2) =
      ∑ u : V, ∑ v ∈ G.neighborFinset u, (G.degree u : ℝ) * G.degree v := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [G.neighborFinset_eq_filter, Finset.sum_filter]
  have hdeg_pos : ∀ p ∈ E_ord, 0 < (G.degree p.1 : ℝ) ∧ 0 < (G.degree p.2 : ℝ) := by
    intro p hp
    have hadj : G.Adj p.1 p.2 := (Finset.mem_filter.1 hp).2
    have h1 : 0 < G.degree p.1 := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.2 ⟨p.2, (mem_neighborFinset _ _ _).2 hadj⟩
    have h2 : 0 < G.degree p.2 := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.2 ⟨p.1, (mem_neighborFinset _ _ _).2 hadj.symm⟩
    exact ⟨Nat.cast_pos.2 h1, Nat.cast_pos.2 h2⟩
  have hamgm : ∀ a b : ℝ, 0 < a → 0 < b → 2 / Real.sqrt (a * b) ≤ 1 / a + 1 / b := by
    intro a b ha hb
    have hsa : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
    have hsb : 0 < Real.sqrt b := Real.sqrt_pos.2 hb
    have hsq : 0 ≤ (1 / Real.sqrt a - 1 / Real.sqrt b) ^ 2 := sq_nonneg _
    have hmul : Real.sqrt (a * b) = Real.sqrt a * Real.sqrt b := Real.sqrt_mul ha.le b
    rw [hmul]
    have h1 : (1 / Real.sqrt a) ^ 2 = 1 / a := by rw [div_pow, one_pow, Real.sq_sqrt ha.le]
    have h2 : (1 / Real.sqrt b) ^ 2 = 1 / b := by rw [div_pow, one_pow, Real.sq_sqrt hb.le]
    have h3 : 2 * (1 / Real.sqrt a) * (1 / Real.sqrt b) = 2 / (Real.sqrt a * Real.sqrt b) := by ring
    nlinarith
  have hinv1 : (∑ p ∈ E_ord, (1 : ℝ) / G.degree p.1) ≤ Fintype.card V := by
    have heq : (∑ p ∈ E_ord, (1 : ℝ) / G.degree p.1) =
        ∑ u : V, ∑ _v ∈ G.neighborFinset u, (1 : ℝ) / G.degree u := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [G.neighborFinset_eq_filter, Finset.sum_filter]
    rw [heq]
    calc ∑ u : V, ∑ _v ∈ G.neighborFinset u, (1 : ℝ) / G.degree u
        = ∑ u : V, (G.degree u : ℝ) * (1 / G.degree u) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul]
      _ ≤ ∑ _u : V, (1 : ℝ) := by
          refine Finset.sum_le_sum fun u _ => ?_
          by_cases hu : G.degree u = 0
          · simp [hu]
          · have hpos : (G.degree u : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hu
            rw [mul_one_div_cancel hpos]
      _ = Fintype.card V := by simp
  have hinv2 : (∑ p ∈ E_ord, (1 : ℝ) / G.degree p.2) ≤ Fintype.card V := by
    have hswap : (∑ p ∈ E_ord, (1 : ℝ) / G.degree p.2) =
        ∑ p ∈ E_ord, (1 : ℝ) / G.degree p.1 := by
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [E_ord, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp.symm
      · intro p1 _ p2 _ h
        ext <;> simp_all [Prod.ext_iff]
      · intro p hp
        refine ⟨(p.2, p.1), ?_, by ext <;> rfl⟩
        simp only [E_ord, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp.symm
      · intro p _
        rfl
    rw [hswap]
    exact hinv1
  have hsum_inv_sqrt :
      (∑ p ∈ E_ord, (1 : ℝ) / Real.sqrt ((G.degree p.1 : ℝ) * G.degree p.2)) ≤ Fintype.card V := by
    have hle : 2 * (∑ p ∈ E_ord, (1 : ℝ) / Real.sqrt ((G.degree p.1 : ℝ) * G.degree p.2)) ≤
        (∑ p ∈ E_ord, (1 : ℝ) / G.degree p.1) + (∑ p ∈ E_ord, (1 : ℝ) / G.degree p.2) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p hp => ?_
      have ⟨h1, h2⟩ := hdeg_pos p hp
      simpa only [mul_div_assoc', mul_one] using hamgm _ _ h1 h2
    linarith
  let A_sum : ℝ := ∑ p ∈ E_ord, Real.sqrt ((G.degree p.1 : ℝ) * G.degree p.2)
  have hcs1 : (E_ord.card : ℝ) ^ 2 ≤ A_sum * Fintype.card V := by
    let f : V × V → ℝ := fun p => Real.sqrt (Real.sqrt ((G.degree p.1 : ℝ) * G.degree p.2))
    let g : V × V → ℝ := fun p => 1 / Real.sqrt (Real.sqrt ((G.degree p.1 : ℝ) * G.degree p.2))
    have hprod : (∑ p ∈ E_ord, f p * g p) = E_ord.card := by
      calc ∑ p ∈ E_ord, f p * g p
          = ∑ _p ∈ E_ord, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun p hp => ?_
            have ⟨h1, h2⟩ := hdeg_pos p hp
            have hf : f p ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (Real.sqrt_pos.2 (mul_pos h1 h2)))
            dsimp [f, g]
            rw [mul_one_div_cancel hf]
        _ = E_ord.card := by simp
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq E_ord f g
    rw [hprod] at hcs
    have hfsq : (∑ p ∈ E_ord, f p ^ 2) = A_sum := by
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp [f]
      exact Real.sq_sqrt (Real.sqrt_nonneg _)
    have hgsq : (∑ p ∈ E_ord, g p ^ 2) =
        ∑ p ∈ E_ord, (1 : ℝ) / Real.sqrt ((G.degree p.1 : ℝ) * G.degree p.2) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp [g]
      rw [div_pow, one_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
    rw [hfsq, hgsq] at hcs
    have hA_nn : 0 ≤ A_sum := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
    exact hcs.trans (mul_le_mul_of_nonneg_left hsum_inv_sqrt hA_nn)
  have hcs2 : A_sum ^ 2 ≤ (E_ord.card : ℝ) * ∑ p ∈ E_ord, (G.degree p.1 : ℝ) * G.degree p.2 := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := E_ord)
      (f := fun p => Real.sqrt ((G.degree p.1 : ℝ) * G.degree p.2))
    have hsq : (∑ p ∈ E_ord, Real.sqrt ((G.degree p.1 : ℝ) * G.degree p.2) ^ 2) =
        ∑ p ∈ E_ord, (G.degree p.1 : ℝ) * G.degree p.2 := by
      refine Finset.sum_congr rfl fun p _ => Real.sq_sqrt (by positivity)
    rw [hsq] at hcs
    exact hcs
  have hreal : ((2 * G.edgeFinset.card : ℕ) : ℝ) ^ 3 ≤
      ((Fintype.card V : ℕ) : ℝ) ^ 2 *
        ((∑ u : V, ∑ v ∈ G.neighborFinset u, G.degree u * G.degree v : ℕ) : ℝ) := by
    have hcpos : (0 : ℝ) < E_ord.card := by
      rw [hE_card]
      exact_mod_cast (by omega : 0 < 2 * G.edgeFinset.card)
    have h1 : (E_ord.card : ℝ) ^ 4 ≤ (A_sum * Fintype.card V) ^ 2 := by
      have hsq := mul_self_le_mul_self (by positivity) hcs1
      simpa only [sq] using (by nlinarith : (E_ord.card : ℝ) ^ 4 ≤ (A_sum * Fintype.card V) ^ 2)
    have h2 : (A_sum * Fintype.card V) ^ 2 ≤
        (E_ord.card : ℝ) * (Fintype.card V : ℝ) ^ 2 *
          ∑ p ∈ E_ord, (G.degree p.1 : ℝ) * G.degree p.2 := by
      have hnv : 0 ≤ (Fintype.card V : ℝ) ^ 2 := sq_nonneg _
      calc (A_sum * Fintype.card V) ^ 2 = A_sum ^ 2 * (Fintype.card V : ℝ) ^ 2 := by ring
        _ ≤ ((E_ord.card : ℝ) * ∑ p ∈ E_ord, (G.degree p.1 : ℝ) * G.degree p.2) *
              (Fintype.card V : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hcs2 hnv
        _ = (E_ord.card : ℝ) * (Fintype.card V : ℝ) ^ 2 *
              ∑ p ∈ E_ord, (G.degree p.1 : ℝ) * G.degree p.2 := by ring
    have h3 : (E_ord.card : ℝ) * (E_ord.card : ℝ) ^ 3 ≤
        (E_ord.card : ℝ) * ((Fintype.card V : ℝ) ^ 2 *
          ∑ p ∈ E_ord, (G.degree p.1 : ℝ) * G.degree p.2) := by
      nlinarith
    have h4 := le_of_mul_le_mul_left h3 hcpos
    rw [hE_card] at h4
    rw [hE_sum] at h4
    push_cast at h4 ⊢
    exact h4
  exact_mod_cast hreal

lemma lower_density_bound {n : ℕ} {V : Type} [Fintype V] (hcard : Fintype.card V = 5 * n)
    (hn : 0 < n) (G : SimpleGraph V) (hEpos : 0 < G.edgeFinset.card)
    (hadj : ∀ u v : V, G.Adj u v →
      5 * n ^ 2 + 5 + ∑ a ∈ G.neighborFinset u, G.degree a + ∑ b ∈ G.neighborFinset v, G.degree b ≤
        3 * G.edgeFinset.card) :
    271 * n ^ 2 < 125 * G.edgeFinset.card := by
  classical
  set E := G.edgeFinset.card
  let P (u : V) := ∑ a ∈ G.neighborFinset u, G.degree a
  have hsum_deg : ∑ u : V, ∑ _v ∈ G.neighborFinset u, 1 = 2 * E := by
    calc ∑ u : V, ∑ _v ∈ G.neighborFinset u, 1
        = ∑ u : V, G.degree u := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_const, G.card_neighborFinset_eq_degree, smul_eq_mul, mul_one]
      _ = 2 * E := G.sum_degrees_eq_twice_card_edges
  have hsum_P1 : ∑ u : V, ∑ _v ∈ G.neighborFinset u, P u =
      ∑ u : V, ∑ a ∈ G.neighborFinset u, G.degree u * G.degree a := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_const, G.card_neighborFinset_eq_degree, smul_eq_mul, Finset.mul_sum]
  have hsum_P2 : ∑ u : V, ∑ v ∈ G.neighborFinset u, P v =
      ∑ u : V, ∑ a ∈ G.neighborFinset u, G.degree u * G.degree a := by
    calc ∑ u : V, ∑ v ∈ G.neighborFinset u, P v
        = ∑ u : V, ∑ v : V, if G.Adj u v then P v else 0 := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [G.neighborFinset_eq_filter, Finset.sum_filter]
      _ = ∑ v : V, ∑ u : V, if G.Adj v u then P v else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
          simp [adj_comm]
      _ = ∑ v : V, ∑ _u ∈ G.neighborFinset v, P v := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [G.neighborFinset_eq_filter, Finset.sum_filter]
      _ = ∑ u : V, ∑ a ∈ G.neighborFinset u, G.degree u * G.degree a := hsum_P1
  have hsum_le : ∑ u : V, ∑ v ∈ G.neighborFinset u, (5 * n ^ 2 + 5 + P u + P v) ≤
      ∑ u : V, ∑ _v ∈ G.neighborFinset u, (3 * E) :=
    Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v hv =>
      hadj u v ((mem_neighborFinset _ _ _).1 hv)
  have hlhs_expand : ∑ u : V, ∑ v ∈ G.neighborFinset u, (5 * n ^ 2 + 5 + P u + P v) =
      2 * E * (5 * n ^ 2 + 5) +
        (∑ u : V, ∑ _v ∈ G.neighborFinset u, P u) +
        (∑ u : V, ∑ v ∈ G.neighborFinset u, P v) := by
    have h1 : ∀ u : V, ∑ v ∈ G.neighborFinset u, (5 * n ^ 2 + 5 + P u + P v) =
        (G.neighborFinset u).card * (5 * n ^ 2 + 5) +
          (∑ _v ∈ G.neighborFinset u, P u) + (∑ v ∈ G.neighborFinset u, P v) := by
      intro u
      simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      ring
    simp_rw [h1, Finset.sum_add_distrib]
    congr 2
    rw [← Finset.sum_mul]
    congr 1
    simpa [G.card_neighborFinset_eq_degree] using G.sum_degrees_eq_twice_card_edges
  have hrhs_expand : ∑ u : V, ∑ _v ∈ G.neighborFinset u, (3 * E) = 2 * E * (3 * E) := by
    simp only [Finset.sum_const, smul_eq_mul, ← Finset.sum_mul]
    congr 1
    simpa [G.card_neighborFinset_eq_degree] using G.sum_degrees_eq_twice_card_edges
  rw [hlhs_expand, hrhs_expand, hsum_P1, hsum_P2] at hsum_le
  set S3 := ∑ u : V, ∑ a ∈ G.neighborFinset u, G.degree u * G.degree a
  have hhalf : E * (5 * n ^ 2 + 5) + S3 ≤ 3 * E ^ 2 := by
    have : 2 * (E * (5 * n ^ 2 + 5) + S3) ≤ 2 * (3 * E ^ 2) := by linarith
    omega
  have hbr := blakley_roy_three G
  rw [hcard] at hbr
  change (2 * E) ^ 3 ≤ (5 * n) ^ 2 * S3 at hbr
  have hmul : (5 * n) ^ 2 * (E * (5 * n ^ 2 + 5) + S3) ≤ (5 * n) ^ 2 * (3 * E ^ 2) :=
    Nat.mul_le_mul_left _ hhalf
  have hcomb : 25 * n ^ 2 * E * (5 * n ^ 2 + 5) + 8 * E ^ 3 ≤ 75 * n ^ 2 * E ^ 2 := by
    nlinarith
  have hquad : 8 * E ^ 2 + 125 * n ^ 4 + 125 * n ^ 2 ≤ 75 * n ^ 2 * E := by
    have hE' : E * (8 * E ^ 2 + 125 * n ^ 4 + 125 * n ^ 2) ≤ E * (75 * n ^ 2 * E) := by
      linarith
    exact Nat.le_of_mul_le_mul_left hE' hEpos
  by_contra hcon
  rw [not_lt] at hcon
  have hz : 8 * (E : ℤ) ^ 2 + 125 * (n : ℤ) ^ 4 + 125 * (n : ℤ) ^ 2 ≤ 75 * (n : ℤ) ^ 2 * E := by
    exact_mod_cast hquad
  have hcZ : 125 * (E : ℤ) ≤ 271 * (n : ℤ) ^ 2 := by exact_mod_cast hcon
  have hnZ : (1 : ℤ) ≤ n := by exact_mod_cast hn
  set t : ℤ := 271 * (n : ℤ) ^ 2 - 125 * (E : ℤ)
  have ht : 0 ≤ t := by linarith
  have hid : (125 : ℤ) ^ 2 * (8 * (E : ℤ) ^ 2 - 75 * (n : ℤ) ^ 2 * E + 125 * (n : ℤ) ^ 4) =
      28 * (n : ℤ) ^ 4 + 5039 * (n : ℤ) ^ 2 * t + 8 * t ^ 2 := by
    dsimp [t]
    ring
  have hpos : (0 : ℤ) < 28 * (n : ℤ) ^ 4 + 5039 * (n : ℤ) ^ 2 * t + 8 * t ^ 2 := by
    have hn4 : (1 : ℤ) ≤ (n : ℤ) ^ 4 := by nlinarith
    have hnt : 0 ≤ (n : ℤ) ^ 2 * t := by positivity
    have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
    linarith
  nlinarith

lemma mantel_subset {V : Type} [Fintype V] (G : SimpleGraph V) (hG : G.CliqueFree 3)
    (U : Finset V) :
    4 * (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ U)).card ≤ U.card ^ 2 := by
  classical
  set eU := (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ U)).card
  let dU (x : V) := (U.filter (G.Adj x)).card
  have hsum_deg : ∑ x ∈ U, dU x = 2 * eU := by
    have h1 : (∑ x : V, ∑ y : V, if G.Adj x y ∧ x ∈ U ∧ y ∈ U then 1 else 0) = 2 * eU := by
      convert sum_adj_filter_eq_twice_card G (fun x y => x ∈ U ∧ y ∈ U)
        (fun _ _ h => ⟨h.2, h.1⟩) (fun e => ∀ x ∈ e, x ∈ U) (fun x y => by
          simp only [Sym2.mem_iff]
          constructor
          · intro h; exact ⟨h x (Or.inl rfl), h y (Or.inr rfl)⟩
          · rintro ⟨hx, hy⟩ z (rfl | rfl) <;> assumption)
    have h2 : ∑ x : V, ∑ y : V, (if G.Adj x y ∧ x ∈ U ∧ y ∈ U then 1 else 0) =
        ∑ x ∈ U, dU x := by
      calc ∑ x : V, ∑ y : V, (if G.Adj x y ∧ x ∈ U ∧ y ∈ U then 1 else 0)
          = ∑ x : V, if x ∈ U then ∑ y : V, (if y ∈ U then (if G.Adj x y then 1 else 0) else 0) else 0 := by
            refine Finset.sum_congr rfl fun x _ => ?_
            by_cases hx : x ∈ U
            · rw [if_pos hx]
              refine Finset.sum_congr rfl fun y _ => by by_cases hy : y ∈ U <;> simp [hx, hy]
            · rw [if_neg hx]
              simp [hx]
        _ = ∑ x ∈ U, ∑ y ∈ U, (if G.Adj x y then 1 else 0) := by
            simp_rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        _ = ∑ x ∈ U, dU x := by
            refine Finset.sum_congr rfl fun x _ => ?_
            exact (Finset.card_filter _ _).symm
    exact h2.symm.trans h1
  have hadj_sum : ∀ x ∈ U, ∀ y ∈ U, G.Adj x y → dU x + dU y ≤ U.card := by
    intro x _ y _ hxy
    have hdisj : Disjoint (U.filter (G.Adj x)) (U.filter (G.Adj y)) := by
      rw [Finset.disjoint_left]
      intro z hzx hzy
      exact tri hG (Finset.mem_filter.1 hzx).2.symm (Finset.mem_filter.1 hzy).2.symm hxy
    have hsub : U.filter (G.Adj x) ∪ U.filter (G.Adj y) ⊆ U :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hsub
  have hsq_bound : 2 * ∑ x ∈ U, dU x ^ 2 ≤ U.card * (2 * eU) := by
    have hle : ∑ x ∈ U, ∑ y ∈ U, (if G.Adj x y then dU x + dU y else 0) ≤
        ∑ x ∈ U, ∑ y ∈ U, (if G.Adj x y then U.card else 0) :=
      Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => by
        by_cases hxy : G.Adj x y
        · simp [hxy, hadj_sum x hx y hy hxy]
        · simp [hxy]
    have hlhs : ∑ x ∈ U, ∑ y ∈ U, (if G.Adj x y then dU x + dU y else 0) =
        2 * ∑ x ∈ U, dU x ^ 2 := by
      have hsplit : ∑ x ∈ U, ∑ y ∈ U, (if G.Adj x y then dU x + dU y else 0) =
          (∑ x ∈ U, ∑ y ∈ U, (if G.Adj x y then dU x else 0)) +
          (∑ x ∈ U, ∑ y ∈ U, (if G.Adj x y then dU y else 0)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => by by_cases h : G.Adj x y <;> simp [h]
      have hL : ∑ x ∈ U, ∑ y ∈ U, (if G.Adj x y then dU x else 0) = ∑ x ∈ U, dU x ^ 2 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, sq]
      have hR : ∑ x ∈ U, ∑ y ∈ U, (if G.Adj x y then dU y else 0) = ∑ x ∈ U, dU x ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        have heq : ∑ x ∈ U, (if G.Adj x y then dU y else 0) =
            ∑ x ∈ U, (if G.Adj y x then dU y else 0) :=
          Finset.sum_congr rfl fun x _ => by simp [adj_comm]
        rw [heq, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, sq]
      rw [hsplit, hL, hR]
      omega
    have hrhs : ∑ x ∈ U, ∑ y ∈ U, (if G.Adj x y then U.card else 0) = U.card * (2 * eU) := by
      have h1 : ∑ x ∈ U, ∑ y ∈ U, (if G.Adj x y then U.card else 0) =
          ∑ x ∈ U, dU x * U.card := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      rw [h1, ← Finset.sum_mul, hsum_deg, mul_comm]
    omega
  have hcs := sq_sum_le_card_mul_sum_sq (s := U) (f := dU)
  rw [hsum_deg] at hcs
  rcases Nat.eq_zero_or_pos eU with he0 | hepos
  · simp [he0]
  · have hmul : eU * (4 * eU) ≤ eU * U.card ^ 2 := by
      have h1 : 4 * eU ^ 2 ≤ U.card * (U.card * eU) := by
        have hmul_eq : U.card * (2 * eU) = 2 * (U.card * eU) := by ring
        have h2 : ∑ x ∈ U, dU x ^ 2 ≤ U.card * eU := by omega
        have h3 := Nat.mul_le_mul_left U.card h2
        linarith
      nlinarith
    exact Nat.le_of_mul_le_mul_left hmul hepos

lemma indep_cut {n : ℕ} {V : Type} [Fintype V] (hcard : Fintype.card V = 5 * n)
    (G : SimpleGraph V) (hG : G.CliqueFree 3)
    (I : Finset V) (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) (hIcard : 3 * n ≤ I.card) :
    ∃ S : Finset V,
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card ≤ n ^ 2 := by
  classical
  refine ⟨I, ?_⟩
  let U := (univ : Finset V) \ I
  have hsub : G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ I ↔ y ∈ I)) ⊆
      G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ U) := by
    intro e he
    rw [Finset.mem_filter] at he ⊢
    refine ⟨he.1, ?_⟩
    induction e using Sym2.ind with
    | h x y =>
      rw [same_mk] at he
      have hxy : G.Adj x y := mem_edgeFinset.1 he.1
      have hx : x ∉ I := fun hxI => hI x hxI y (he.2.mp hxI) hxy
      have hy : y ∉ I := fun hyI => hI x (he.2.mpr hyI) y hyI hxy
      intro z hz
      rcases Sym2.mem_iff.1 hz with rfl | rfl <;> simp [U, hx, hy]
  have hUcard : U.card ≤ 2 * n := by
    have h1 := Finset.card_sdiff_add_card_inter (univ : Finset V) I
    have h2 : (univ : Finset V) ∩ I = I := Finset.univ_inter I
    rw [h2, Finset.card_univ, hcard] at h1
    change U.card + I.card = 5 * n at h1
    omega
  have hm := mantel_subset G hG U
  have hm2 : 4 * (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ U)).card ≤ 4 * n ^ 2 := by
    have hsq : U.card ^ 2 ≤ (2 * n) ^ 2 := Nat.pow_le_pow_left hUcard 2
    nlinarith
  have hle := Finset.card_le_card hsub
  omega

lemma erase_total {V : Type} [DecidableEq V] (W : Finset V) {x : V} (hx : x ∈ W)
    (w : V → V → ℕ) (sym : ∀ i j, w i j = w j i) (diag : w x x = 0) :
    (∑ i ∈ W, ∑ j ∈ W, w i j) =
      (∑ i ∈ W.erase x, ∑ j ∈ W.erase x, w i j) + 2 * (∑ j ∈ W.erase x, w x j) := by
  let T := W.erase x
  have nx : x ∉ T := Finset.notMem_erase _ _
  have eqW : insert x T = W := Finset.insert_erase hx
  change (∑ i ∈ W, ∑ j ∈ W, w i j) = (∑ i ∈ T, ∑ j ∈ T, w i j) + 2 * ∑ j ∈ T, w x j
  conv_lhs => rw [← eqW]
  simp only [Finset.sum_insert nx, diag, zero_add, Finset.sum_add_distrib]
  have swap : (∑ i ∈ T, w i x) = ∑ i ∈ T, w x i := Finset.sum_congr rfl fun i _ => sym i x
  omega

lemma extend_color {V : Type} [DecidableEq V] (W : Finset V) {x : V} (hx : x ∈ W)
    (w : V → V → ℕ) (sym : ∀ i j, w i j = w j i) (diag : ∀ i, w i i = 0) (c : V → Bool) :
    ∃ f : V → Bool, (∑ i ∈ W, ∑ j ∈ W, if f i = f j then w i j else 0) ≤
      (∑ i ∈ W.erase x, ∑ j ∈ W.erase x, if c i = c j then w i j else 0) +
        2 * ((∑ j ∈ W.erase x, w x j) / 2) := by
  classical
  let T := W.erase x
  let count (b : Bool) := ∑ j ∈ T, if b = c j then w x j else 0
  have partition : count false + count true = ∑ j ∈ T, w x j := by
    dsimp [count]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases c j <;> simp
  have pick : ∃ b : Bool, count b ≤ (∑ j ∈ T, w x j) / 2 := by
    by_cases b : count false ≤ count true
    · exact ⟨false, by omega⟩
    · exact ⟨true, by omega⟩
  obtain ⟨b, hb⟩ := pick
  let f i := if i = x then b else c i
  let cost (i j : V) := if f i = f j then w i j else 0
  have sy (i j : V) : cost i j = cost j i := by
    by_cases e : f i = f j
    · simp [cost, e, sym i j]
    · simp [cost, e, Ne.symm e]
  have eq := erase_total W hx cost sy (by simp [cost, diag])
  have agree (i : V) (h : i ∈ T) : f i = c i := if_neg (Finset.mem_erase.mp h).1
  have row : (∑ j ∈ T, cost x j) = count b := by
    refine Finset.sum_congr rfl fun j hj => ?_
    simp [cost, agree _ hj, f]
  have sub : (∑ i ∈ T, ∑ j ∈ T, cost i j) =
      ∑ i ∈ T, ∑ j ∈ T, if c i = c j then w i j else 0 := by
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    simp [cost, agree _ hi, agree _ hj]
  refine ⟨f, ?_⟩
  change (∑ i ∈ W, ∑ j ∈ W, cost i j) ≤
    (∑ i ∈ T, ∑ j ∈ T, if c i = c j then w i j else 0) + 2 * ((∑ j ∈ T, w x j) / 2)
  change (∑ i ∈ W, ∑ j ∈ W, cost i j) =
    (∑ i ∈ T, ∑ j ∈ T, cost i j) + 2 * (∑ j ∈ T, cost x j) at eq
  rw [eq, sub, row]
  omega

lemma extend_bipartite {V : Type} [Fintype V] (G : SimpleGraph V) (W : Finset V) (b : V → Bool)
    (hproper : ∀ x ∈ W, ∀ y ∈ W, G.Adj x y → b x ≠ b y) :
    ∃ S : Finset V,
      2 * (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card +
        (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ W)).card ≤ G.edgeFinset.card := by
  classical
  let w (i j : V) : ℕ := if G.Adj i j then 1 else 0
  have sym (i j : V) : w i j = w j i := by simp only [w, G.adj_comm i j]
  have diag (i : V) : w i i = 0 := by simp [w]
  let edges (T : Finset V) := ∑ i ∈ T, ∑ j ∈ T, w i j
  let cost (T : Finset V) (f : V → Bool) := ∑ i ∈ T, ∑ j ∈ T, if f i = f j then w i j else 0
  have more (U : Finset V) : ∃ f, 2 * cost (W ∪ U) f + edges W ≤ edges (W ∪ U) + 2 * cost W b := by
    induction U using Finset.induction_on with
    | empty => exact ⟨b, by simp [add_comm]⟩
    | @insert x U _ ih =>
      obtain ⟨f, bound⟩ := ih
      by_cases old : x ∈ W ∪ U
      · have eq : W ∪ insert x U = W ∪ U := by rw [Finset.union_insert, Finset.insert_eq_of_mem old]
        exact ⟨f, by rwa [eq]⟩
      · let T := W ∪ insert x U
        have tx : x ∈ T := Finset.mem_union_right _ (Finset.mem_insert_self _ _)
        have er : T.erase x = W ∪ U := by
          change (W ∪ insert x U).erase x = _
          rw [Finset.union_insert, Finset.erase_insert old]
        obtain ⟨g, extra⟩ := extend_color T tx w sym diag f
        have inc := erase_total T tx w sym (diag x)
        rw [er] at extra inc
        change cost T g ≤ cost (W ∪ U) f + 2 * ((∑ j ∈ W ∪ U, w x j) / 2) at extra
        change edges T = edges (W ∪ U) + 2 * (∑ j ∈ W ∪ U, w x j) at inc
        refine ⟨g, ?_⟩
        change 2 * cost T g + edges W ≤ edges T + 2 * cost W b
        omega
  obtain ⟨f, hf⟩ := more univ
  have allVerts : W ∪ univ = univ := Finset.eq_univ_of_forall fun x => Finset.mem_union_right _ (Finset.mem_univ x)
  rw [allVerts] at hf
  have hzero : cost W b = 0 := by
    refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
    by_cases hij : G.Adj i j
    · simp [hproper i hi j hj hij]
    · simp [w, hij]
  rw [hzero, mul_zero, add_zero] at hf
  let S := univ.filter (fun x : V => f x = true)
  have hcost_eq : cost univ f = 2 * (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card := by
    have h1 : (∑ x : V, ∑ y : V, if G.Adj x y ∧ f x = f y then 1 else 0) =
        2 * (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card := by
      convert sum_adj_filter_eq_twice_card G (fun x y => f x = f y)
        (fun _ _ h => h.symm) (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))
        (fun x y => by
          rw [same_mk]
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          cases f x <;> cases f y <;> simp)
    have h2 : cost univ f = ∑ x : V, ∑ y : V, if G.Adj x y ∧ f x = f y then 1 else 0 := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      by_cases hx : f x = f y <;> by_cases hadj : G.Adj x y <;> simp [w, hx, hadj]
    exact h2.trans h1
  have hedgesW : edges W = 2 * (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ W)).card := by
    have h1 : (∑ x : V, ∑ y : V, if G.Adj x y ∧ x ∈ W ∧ y ∈ W then 1 else 0) =
        2 * (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ W)).card := by
      convert sum_adj_filter_eq_twice_card G (fun x y => x ∈ W ∧ y ∈ W)
        (fun _ _ h => ⟨h.2, h.1⟩) (fun e => ∀ x ∈ e, x ∈ W)
        (fun x y => by
          simp only [Sym2.mem_iff]
          constructor
          · intro h; exact ⟨h x (Or.inl rfl), h y (Or.inr rfl)⟩
          · rintro ⟨hx, hy⟩ z (rfl | rfl) <;> assumption)
    have h2 : edges W = ∑ x : V, ∑ y : V, (if G.Adj x y ∧ x ∈ W ∧ y ∈ W then 1 else 0) := by
      calc edges W = ∑ x : V, if x ∈ W then ∑ y : V, if y ∈ W then w x y else 0 else 0 := by
            simp_rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
            rfl
        _ = ∑ x : V, ∑ y : V, (if G.Adj x y ∧ x ∈ W ∧ y ∈ W then 1 else 0) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            by_cases hx : x ∈ W
            · rw [if_pos hx]
              refine Finset.sum_congr rfl fun y _ => by by_cases hy : y ∈ W <;> simp [w, hx, hy]
            · rw [if_neg hx]
              simp [hx]
    exact h2.trans h1
  have hedgesUniv : edges univ = 2 * G.edgeFinset.card := by
    have h1 : (∑ x : V, ∑ y : V, if G.Adj x y ∧ True then 1 else 0) =
        2 * (G.edgeFinset.filter (fun _ => True)).card := by
      convert sum_adj_filter_eq_twice_card G (fun _ _ => True)
        (fun _ _ h => h) (fun _ => True) (fun _ _ => Iff.rfl)
    have h2 : edges univ = ∑ x : V, ∑ y : V, if G.Adj x y ∧ True then 1 else 0 := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      by_cases hadj : G.Adj x y <;> simp [w, hadj]
    simpa using h2.trans h1
  rw [hcost_eq, hedgesW, hedgesUniv] at hf
  exact ⟨S, by omega⟩

lemma neighbor_cut {V : Type} [Fintype V] (G : SimpleGraph V) (hG : G.CliqueFree 3) (v : V) :
    (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e,
      (x ∈ G.neighborFinset v ↔ y ∈ G.neighborFinset v))).card +
      ∑ u ∈ G.neighborFinset v, G.degree u ≤ G.edgeFinset.card := by
  classical
  have hsub1 : (G.neighborFinset v).biUnion (fun u => G.incidenceFinset u) ⊆
      G.edgeFinset.filter (fun e => ¬ ∀ x ∈ e, x ∉ G.neighborFinset v) := by
    intro e he
    rw [Finset.mem_biUnion] at he
    obtain ⟨u, hu, heu⟩ := he
    rw [mem_incidenceFinset] at heu
    rw [Finset.mem_filter, mem_edgeFinset]
    exact ⟨heu.1, fun h => h u heu.2 hu⟩
  have hdisj : (G.neighborFinset v : Set V).PairwiseDisjoint (fun u => G.incidenceFinset u) := by
    intro a ha b hb hab
    rw [Function.onFun, Finset.disjoint_left]
    intro e hea heb
    rw [mem_incidenceFinset] at hea heb
    have he : e = s(a, b) := (Sym2.mem_and_mem_iff hab).1 ⟨hea.2, heb.2⟩
    have hadj : G.Adj a b := by
      have := hea.1
      rw [he] at this
      exact this
    exact tri hG ((mem_neighborFinset _ _ _).1 (Finset.mem_coe.1 ha))
      ((mem_neighborFinset _ _ _).1 (Finset.mem_coe.1 hb)) hadj
  have hcard := card_biUnion hdisj
  simp only [card_incidenceFinset_eq_degree] at hcard
  have h1 := Finset.card_le_card hsub1
  have h2 := Finset.card_filter_add_card_filter_not (s := G.edgeFinset)
    (fun e => ∀ x ∈ e, x ∉ G.neighborFinset v)
  have hsub2 : G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e,
        (x ∈ G.neighborFinset v ↔ y ∈ G.neighborFinset v)) ⊆
      G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∉ G.neighborFinset v) := by
    intro e he
    rw [Finset.mem_filter] at he ⊢
    obtain ⟨he1, he2⟩ := he
    refine ⟨he1, ?_⟩
    induction e using Sym2.ind with
    | h x y =>
      rw [same_mk] at he2
      rw [mem_edgeFinset, mem_edgeSet] at he1
      simp only [mem_neighborFinset] at he2 ⊢
      have hx : ¬ G.Adj v x := fun h => tri hG h (he2.1 h) he1
      have hy : ¬ G.Adj v y := fun h => tri hG (he2.2 h) h he1
      intro z hz
      rcases Sym2.mem_iff.1 hz with rfl | rfl <;> assumption
  have h3 := Finset.card_le_card hsub2
  omega

lemma no_c5_cut {n : ℕ} {V : Type} [Fintype V] (hcard : Fintype.card V = 5 * n) (hn : 0 < n)
    (G : SimpleGraph V) (hG : G.CliqueFree 3)
    (hnoC5 : ¬ ∃ a b c d e : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a) :
    ∃ S : Finset V,
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card ≤ n ^ 2 := by
  classical
  have hne : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  let p (v : V) := ∑ u ∈ G.neighborFinset v, G.degree u
  obtain ⟨v, -, hv⟩ := Finset.exists_max_image (univ : Finset V) p Finset.univ_nonempty
  have hsw : ∑ w : V, p w = ∑ u : V, G.degree u ^ 2 := by
    calc ∑ w : V, p w
        = ∑ w : V, ∑ u : V, if G.Adj w u then G.degree u else 0 := by
          refine Finset.sum_congr rfl fun w _ => ?_
          dsimp [p]
          rw [G.neighborFinset_eq_filter, Finset.sum_filter]
      _ = ∑ u : V, ∑ w : V, if G.Adj w u then G.degree u else 0 := Finset.sum_comm
      _ = ∑ u : V, G.degree u ^ 2 := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, sq]
          congr 1
          rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
          congr 1
          ext w
          simp [adj_comm]
  have hmax : ∑ u : V, G.degree u ^ 2 ≤ (5 * n) * p v := by
    calc ∑ u : V, G.degree u ^ 2 = ∑ w : V, p w := hsw.symm
      _ ≤ ∑ _w : V, p v := Finset.sum_le_sum fun w _ => hv w (Finset.mem_univ w)
      _ = (5 * n) * p v := by rw [Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul]
  have hcs : (2 * G.edgeFinset.card) ^ 2 ≤ (5 * n) * ∑ u : V, G.degree u ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset V)) (f := fun u => G.degree u)
    rw [Finset.card_univ, hcard, G.sum_degrees_eq_twice_card_edges] at this
    exact this
  have hpv : 4 * G.edgeFinset.card ^ 2 ≤ (5 * n) ^ 2 * p v := by nlinarith
  let W := (univ : Finset V).filter (fun x => G.Adj v x ∨ ∃ u, G.Adj v u ∧ G.Adj u x)
  let b (x : V) : Bool := decide (G.Adj v x)
  have hproper : ∀ x ∈ W, ∀ y ∈ W, G.Adj x y → b x ≠ b y := by
    intro x hx y hy hxy
    by_cases vx : G.Adj v x <;> by_cases vy : G.Adj v y
    · exact (tri hG vx vy hxy).elim
    · simp [b, vx, vy]
    · simp [b, vx, vy]
    · obtain ⟨a, va, ax⟩ := (Finset.mem_filter.1 hx).2.resolve_left vx
      obtain ⟨c, vc, cy⟩ := (Finset.mem_filter.1 hy).2.resolve_left vy
      exact (hnoC5 ⟨v, a, x, y, c, va, ax, hxy, cy.symm, vc.symm⟩).elim
  have hhits : p v ≤ (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ W)).card := by
    have hsub : (G.neighborFinset v).biUnion (fun u => G.incidenceFinset u) ⊆
        G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ W) := by
      intro e he
      rw [Finset.mem_biUnion] at he
      obtain ⟨u, hu, heu⟩ := he
      rw [mem_incidenceFinset] at heu
      rw [Finset.mem_filter, mem_edgeFinset]
      refine ⟨heu.1, fun z hz => ?_⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      by_cases hzu : z = u
      · subst hzu
        exact Or.inl ((mem_neighborFinset _ _ _).1 hu)
      · have heq : e = s(u, z) := (Sym2.mem_and_mem_iff (Ne.symm hzu)).1 ⟨heu.2, hz⟩
        have hadj : G.Adj u z := by
          have := heu.1
          rw [heq] at this
          exact this
        exact Or.inr ⟨u, (mem_neighborFinset _ _ _).1 hu, hadj⟩
    have hdisj : (G.neighborFinset v : Set V).PairwiseDisjoint (fun u => G.incidenceFinset u) := by
      intro a ha b hb hab
      rw [Function.onFun, Finset.disjoint_left]
      intro e hea heb
      rw [mem_incidenceFinset] at hea heb
      have he : e = s(a, b) := (Sym2.mem_and_mem_iff hab).1 ⟨hea.2, heb.2⟩
      have hadj : G.Adj a b := by
        have := hea.1
        rw [he] at this
        exact this
      exact tri hG ((mem_neighborFinset _ _ _).1 (Finset.mem_coe.1 ha))
        ((mem_neighborFinset _ _ _).1 (Finset.mem_coe.1 hb)) hadj
    have hcard_bi := card_biUnion hdisj
    simp only [card_incidenceFinset_eq_degree] at hcard_bi
    exact hcard_bi.symm.le.trans (Finset.card_le_card hsub)
  obtain ⟨S, hS⟩ := extend_bipartite G W b hproper
  refine ⟨S, ?_⟩
  by_contra hc
  rw [not_le] at hc
  set F := (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card
  set E := G.edgeFinset.card
  have h1 : 2 * (n ^ 2 + 1) + p v ≤ E := by omega
  have h2 : (5 * n) ^ 2 * (2 * n ^ 2 + 2) + 4 * E ^ 2 ≤ (5 * n) ^ 2 * E := by
    have := Nat.mul_le_mul_left ((5 * n) ^ 2) h1
    linarith
  have hz : (50 * (n : ℤ) ^ 4 + 50 * (n : ℤ) ^ 2 + 4 * (E : ℤ) ^ 2 - 25 * (n : ℤ) ^ 2 * E) ≤ 0 := by
    have h2z : ((5 * n : ℕ) : ℤ) ^ 2 * (2 * (n : ℤ) ^ 2 + 2) + 4 * (E : ℤ) ^ 2 ≤
        ((5 * n : ℕ) : ℤ) ^ 2 * (E : ℤ) := by exact_mod_cast h2
    push_cast at h2z
    linarith
  have hnZ : (1 : ℤ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℤ) < 16 * (50 * (n : ℤ) ^ 4 + 50 * (n : ℤ) ^ 2 + 4 * (E : ℤ) ^ 2 -
      25 * (n : ℤ) ^ 2 * E) := by
    have hid : 16 * (50 * (n : ℤ) ^ 4 + 50 * (n : ℤ) ^ 2 + 4 * (E : ℤ) ^ 2 - 25 * (n : ℤ) ^ 2 * E) =
        (8 * (E : ℤ) - 25 * (n : ℤ) ^ 2) ^ 2 + 175 * (n : ℤ) ^ 4 + 800 * (n : ℤ) ^ 2 := by ring
    rw [hid]
    have hsq : 0 ≤ (8 * (E : ℤ) - 25 * (n : ℤ) ^ 2) ^ 2 := sq_nonneg _
    nlinarith
  linarith

lemma pentagon_pattern : ∀ i a b : Fin 5, (a + 1 = b ∨ b + 1 = a) →
    ((a = i + 2 ∨ a = i + 4) ↔ (b = i + 2 ∨ b = i + 4)) →
    (a = i ∧ b = i + 1) ∨ (a = i + 1 ∧ b = i) := by decide +kernel

lemma three_pattern : ∀ a b : Fin 3, a ≠ b →
    (∑ t : Fin 3, if (a = t ↔ b = t) then 1 else 0) = (1 : ℕ) := by decide +kernel

lemma light_pair (n : ℕ) (a : Fin 5 → ℕ) (hs : ∑ i, a i = 5 * n) :
    ∃ i : Fin 5, a i * a (i + 1) ≤ n ^ 2 := by
  have small : ∃ i : Fin 5, a i + a (i + 1) ≤ 2 * n := by
    by_contra! h
    have total : a 0 + (a 1 + (a 2 + (a 3 + a 4))) = 5 * n := by
      simpa only [Fin.sum_univ_five, Nat.add_assoc] using hs
    have h0 : 2 * n < a 0 + a 1 := h 0
    have h1 : 2 * n < a 1 + a 2 := h 1
    have h2 : 2 * n < a 2 + a 3 := h 2
    have h3 : 2 * n < a 3 + a 4 := h 3
    have h4 : 2 * n < a 4 + a 0 := h 4
    omega
  obtain ⟨i, hi⟩ := small
  have hsquare :
      ((a i : ℤ) + a (i + 1)) * ((a i : ℤ) + a (i + 1)) ≤
        (2 * (n : ℤ)) * (2 * (n : ℤ)) := by
    exact_mod_cast (Nat.mul_le_mul hi hi)
  have hp : (a i : ℤ) * a (i + 1) ≤ (n : ℤ) ^ 2 := by
    nlinarith [sq_nonneg ((a i : ℤ) - a (i + 1))]
  exact ⟨i, by exact_mod_cast hp⟩

lemma pentagon_cut {V : Type} [Fintype V] (n : ℕ) (horder : Fintype.card V = 5 * n)
    (G : SimpleGraph V) (f : V → Fin 5)
    (edges : ∀ x y, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x) :
    ∃ S : Finset V,
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card ≤ n ^ 2 := by
  classical
  let fiber (i : Fin 5) := univ.filter (fun x : V => f x = i)
  have total : (∑ i : Fin 5, (fiber i).card) = 5 * n := by
    calc
      _ = (univ : Finset V).card := by
        simpa [fiber] using
          (Finset.sum_card_fiberwise_eq_card_filter (univ : Finset V) (univ : Finset (Fin 5)) f)
      _ = 5 * n := (Finset.card_univ).trans horder
  obtain ⟨i, hi⟩ := light_pair n (fun j => (fiber j).card) total
  let S := univ.filter (fun x : V => f x = i + 2 ∨ f x = i + 4)
  let pairs := fiber i ×ˢ fiber (i + 1)
  let edgeOf (p : V × V) := s(p.1, p.2)
  have sub : G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S)) ⊆
      pairs.image edgeOf := by
    intro e he
    induction e using Sym2.ind with
    | h x y =>
      obtain ⟨hmem, hsame⟩ := Finset.mem_filter.mp he
      have hxy : G.Adj x y := mem_edgeFinset.mp hmem
      have hp := (same_mk S x y).mp hsame
      have colors : (f x = i + 2 ∨ f x = i + 4) ↔ (f y = i + 2 ∨ f y = i + 4) := by
        simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and] using hp
      rcases pentagon_pattern i (f x) (f y) (edges x y hxy) colors with h | h
      · refine Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩
        · simpa [fiber] using h.1
        · simpa [fiber] using h.2
      · refine Finset.mem_image.mpr ⟨(y, x), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
        · simpa [fiber] using h.2
        · simpa [fiber] using h.1
        · exact Sym2.eq_swap
  refine ⟨S, (Finset.card_le_card sub).trans (Finset.card_image_le.trans ?_)⟩
  simpa only [pairs, Finset.card_product] using hi

lemma three_class_cut {V : Type} [Fintype V] (G : SimpleGraph V)
    (c : V → Fin 3) (hproper : ∀ x y, G.Adj x y → c x ≠ c y) :
    ∃ S : Finset V,
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card ≤
        G.edgeFinset.card / 3 := by
  classical
  let side (t : Fin 3) := univ.filter (fun x : V => c x = t)
  let same (t : Fin 3) (e : Sym2 V) := ∀ x ∈ e, ∀ y ∈ e, (x ∈ side t ↔ y ∈ side t)
  let cost (t : Fin 3) := (G.edgeFinset.filter (same t)).card
  have edgeOnce (e : Sym2 V) (he : e ∈ G.edgeFinset) :
      (∑ t : Fin 3, if same t e then 1 else 0) = (1 : ℕ) := by
    induction e using Sym2.ind with
    | h x y =>
      have pair (t : Fin 3) : same t s(x, y) ↔ (c x = t ↔ c y = t) := by
        simpa only [same, side, Finset.mem_filter, Finset.mem_univ, true_and] using
          (same_mk (side t) x y)
      simp_rw [pair]
      exact three_pattern (c x) (c y) (hproper x y (mem_edgeFinset.mp he))
  have total : (∑ t : Fin 3, cost t) = G.edgeFinset.card := by
    calc
      _ = ∑ t : Fin 3, ∑ e ∈ G.edgeFinset, (if same t e then 1 else 0 : ℕ) := by
        refine Finset.sum_congr rfl (fun t _ => ?_)
        dsimp only [cost]
        rw [Finset.card_filter]
      _ = ∑ e ∈ G.edgeFinset, ∑ t : Fin 3, (if same t e then 1 else 0 : ℕ) := Finset.sum_comm
      _ = ∑ _e ∈ G.edgeFinset, (1 : ℕ) := Finset.sum_congr rfl edgeOnce
      _ = _ := by simp
  have cheap : ∃ t : Fin 3, cost t ≤ G.edgeFinset.card / 3 := by
    by_contra! h
    have total' : cost 0 + (cost 1 + cost 2) = G.edgeFinset.card := by
      simpa only [Fin.sum_univ_three, Nat.add_assoc] using total
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    omega
  obtain ⟨t, ht⟩ := cheap
  exact ⟨side t, ht⟩

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_R2_H1_R1.H1 := by
  intro h1 h2 n V instV hcard G hG hmax hlo hhi hpair
  classical
  have hn : 0 < n := by
    by_contra hn0
    have hn_zero : n = 0 := by omega
    rw [hn_zero] at hhi
    omega
  have hEpos : 0 < G.edgeFinset.card := by
    have : 0 < 2 * n ^ 2 := by positivity
    omega
  by_cases hucut : ∃ u v : V, G.Adj u v ∧
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e,
        (x ∈ G.neighborFinset u ∪ G.neighborFinset v ↔
          y ∈ G.neighborFinset u ∪ G.neighborFinset v))).card ≤ n ^ 2
  · obtain ⟨u, v, _, huv⟩ := hucut
    exact ⟨G.neighborFinset u ∪ G.neighborFinset v, huv⟩
  · have hadj : ∀ u v : V, G.Adj u v →
        5 * n ^ 2 + 5 + ∑ a ∈ G.neighborFinset u, G.degree a +
          ∑ b ∈ G.neighborFinset v, G.degree b ≤ 3 * G.edgeFinset.card := by
      intro u v huv
      have hnot : n ^ 2 < (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e,
          (x ∈ G.neighborFinset u ∪ G.neighborFinset v ↔
            y ∈ G.neighborFinset u ∪ G.neighborFinset v))).card := by
        by_contra hle
        exact hucut ⟨u, v, huv, not_lt.1 hle⟩
      have hid := union_neighbor_cut_eq G hG huv
      have hp := hpair u v
      omega
    have hlower : 271 * n ^ 2 < 125 * G.edgeFinset.card :=
      lower_density_bound hcard hn G hEpos hadj
    by_cases hI : ∃ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) ∧ 3 * n ≤ I.card
    · obtain ⟨I, hIind, hIcard⟩ := hI
      exact indep_cut hcard G hG I hIind hIcard
    · have hI' : ∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) → I.card < 3 * n := by
        intro I hIind
        by_contra hle
        exact hI ⟨I, hIind, not_lt.1 hle⟩
      by_cases hnbr : ∃ v : V, G.edgeFinset.card ≤ n ^ 2 + ∑ u ∈ G.neighborFinset v, G.degree u
      · obtain ⟨v, hv⟩ := hnbr
        have hS := neighbor_cut G hG v
        exact ⟨G.neighborFinset v, by omega⟩
      · have hnbr' : ∀ v : V, n ^ 2 + ∑ u ∈ G.neighborFinset v, G.degree u < G.edgeFinset.card := by
          intro v
          by_contra hle
          exact hnbr ⟨v, not_lt.1 hle⟩
        by_cases hbip : ∃ (W : Finset V) (b : V → Bool),
            (∀ x ∈ W, ∀ y ∈ W, G.Adj x y → b x ≠ b y) ∧
            G.edgeFinset.card ≤ 2 * n ^ 2 + 1 +
              (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ W)).card
        · obtain ⟨W, b, hprop, hWcard⟩ := hbip
          obtain ⟨S, hS⟩ := extend_bipartite G W b hprop
          exact ⟨S, by omega⟩
        · have hbip' : ∀ W : Finset V, ∀ b : V → Bool,
              (∀ x ∈ W, ∀ y ∈ W, G.Adj x y → b x ≠ b y) →
              2 * n ^ 2 + 1 + (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ W)).card <
                G.edgeFinset.card := by
            intro W b hprop
            by_contra hle
            exact hbip ⟨W, b, hprop, not_lt.1 hle⟩
          by_cases hC5 : ∃ a b c d e : V,
              G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a
          · by_cases hmap : ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x
            · obtain ⟨f, hf⟩ := hmap
              exact pentagon_cut n hcard G f hf
            · by_cases hmid : G.edgeFinset.card ≤ 3 * n ^ 2 + 2
              · by_cases hcol : ∃ c : V → Fin 3, ∀ x y, G.Adj x y → c x ≠ c y
                · obtain ⟨c, hc⟩ := hcol
                  obtain ⟨S, hS⟩ := three_class_cut G c hc
                  exact ⟨S, hS.trans (by omega)⟩
                · exact h1 n V hcard G hG hmax hlower hmid hI' hnbr' hadj hbip' hC5 hmap hcol
              · exact h2 n V hcard G hG hmax (not_le.1 hmid) hhi hI' hnbr' hadj hbip' hC5 hmap
          · exact no_c5_cut hcard hn G hG hC5

end OMA.R_Erdos23_erdos_23_R2_H1_R1_H1_R1
