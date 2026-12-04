import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Leaf3Subcases

open SimpleGraph Finset

lemma clebsch_five_cuts_cover : ∀ a b : Fin 16,
    (a.val ^^^ b.val = 1 ∨ a.val ^^^ b.val = 2 ∨ a.val ^^^ b.val = 4 ∨
      a.val ^^^ b.val = 8 ∨ a.val ^^^ b.val = 15) →
    (∑ k : Fin 5, if (
      (((if k = 0 then 0 else a.val % 2) + (if k = 1 then 0 else (a.val / 2) % 2) +
        (if k = 2 then 0 else (a.val / 4) % 2) + (if k = 3 then 0 else (a.val / 8) % 2)) % 2 = 0) ↔
      (((if k = 0 then 0 else b.val % 2) + (if k = 1 then 0 else (b.val / 2) % 2) +
        (if k = 2 then 0 else (b.val / 4) % 2) + (if k = 3 then 0 else (b.val / 8) % 2)) % 2 = 0))
      then (1 : ℕ) else 0) = 1 := by
  decide +kernel

lemma wagner_five_cuts_cover : ∀ a b : Fin 8,
    (a + 1 = b ∨ b + 1 = a ∨ a + 4 = b) →
    (∑ k : Fin 5, if (
      ((k = 0 ∧ (a = 0 ∨ a = 1 ∨ a = 3 ∨ a = 6)) ∨
       (k = 1 ∧ (a = 1 ∨ a = 2 ∨ a = 4 ∨ a = 7)) ∨
       (k = 2 ∧ (a = 2 ∨ a = 3 ∨ a = 5 ∨ a = 0)) ∨
       (k = 3 ∧ (a = 3 ∨ a = 4 ∨ a = 6 ∨ a = 1)) ∨
       (k = 4 ∧ (a = 0 ∨ a = 2 ∨ a = 4 ∨ a = 6))) ↔
      ((k = 0 ∧ (b = 0 ∨ b = 1 ∨ b = 3 ∨ b = 6)) ∨
       (k = 1 ∧ (b = 1 ∨ b = 2 ∨ b = 4 ∨ b = 7)) ∨
       (k = 2 ∧ (b = 2 ∨ b = 3 ∨ b = 5 ∨ b = 0)) ∨
       (k = 3 ∧ (b = 3 ∨ b = 4 ∨ b = 6 ∨ b = 1)) ∨
       (k = 4 ∧ (b = 0 ∨ b = 2 ∨ b = 4 ∨ b = 6))))
      then (1 : ℕ) else 0) = 1 := by
  decide +kernel

lemma petersen_embeds_clebsch : ∀ a b : Fin 10,
    ((a.val < 5 ∧ b.val < 5 ∧ (a.val + 1 = b.val ∨ b.val + 1 = a.val ∨
        (a.val = 0 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 0))) ∨
     (5 ≤ a.val ∧ 5 ≤ b.val ∧ ((a.val - 5 + 2) % 5 = b.val - 5 ∨ (b.val - 5 + 2) % 5 = a.val - 5)) ∨
     (a.val + 5 = b.val ∨ b.val + 5 = a.val)) →
    let mp : Fin 10 → Fin 16 := ![1, 3, 2, 6, 9, 5, 12, 10, 4, 8]
    (mp a).val ^^^ (mp b).val = 1 ∨ (mp a).val ^^^ (mp b).val = 2 ∨
      (mp a).val ^^^ (mp b).val = 4 ∨ (mp a).val ^^^ (mp b).val = 8 ∨
      (mp a).val ^^^ (mp b).val = 15 := by
  decide +kernel

lemma grotzsch_embeds_clebsch : ∀ a b : Fin 11,
    ((a.val < 5 ∧ b.val < 5 ∧ ((a.val + 1) % 5 = b.val ∨ (b.val + 1) % 5 = a.val)) ∨
     (a.val < 5 ∧ 5 ≤ b.val ∧ b.val < 10 ∧ ((a.val + 1) % 5 = b.val - 5 ∨ (b.val - 5 + 1) % 5 = a.val)) ∨
     (b.val < 5 ∧ 5 ≤ a.val ∧ a.val < 10 ∧ ((b.val + 1) % 5 = a.val - 5 ∨ (a.val - 5 + 1) % 5 = b.val)) ∨
     (a.val = 10 ∧ 5 ≤ b.val ∧ b.val < 10) ∨
     (b.val = 10 ∧ 5 ≤ a.val ∧ a.val < 10)) →
    let mp : Fin 11 → Fin 16 := ![0, 1, 3, 7, 8, 9, 2, 5, 12, 15, 13]
    (mp a).val ^^^ (mp b).val = 1 ∨ (mp a).val ^^^ (mp b).val = 2 ∨
      (mp a).val ^^^ (mp b).val = 4 ∨ (mp a).val ^^^ (mp b).val = 8 ∨
      (mp a).val ^^^ (mp b).val = 15 := by
  decide +kernel

open scoped Classical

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
    intro u v h
    have h2 := ((hH u v).1 h).2
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp_all
  · congr 1
    ext e
    induction e using Sym2.ind with
    | h x y =>
      simp only [Finset.mem_sdiff, mem_edgeFinset, mem_edgeSet, Finset.mem_filter, same_mk, hH]
      tauto

lemma tri {V : Type} {K : SimpleGraph V} (hK : K.CliqueFree 3) {a b c : V}
    (hab : K.Adj a b) (hac : K.Adj a c) (hbc : K.Adj b c) : False :=
  hK {a, b, c} (is3Clique_triple_iff.2 ⟨hab, hac, hbc⟩)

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

lemma mantel_subset {V : Type} [Fintype V] (G : SimpleGraph V) (hG : G.CliqueFree 3)
    (U : Finset V) :
    4 * (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ U)).card ≤ U.card ^ 2 := by
  classical
  set eU := (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ U)).card
  have hdeg_sum : ∑ u ∈ U, (U.filter (G.Adj u)).card = 2 * eU := by
    have h1 : (∑ u ∈ U, (U.filter (G.Adj u)).card) =
        ∑ u : V, ∑ v : V, if G.Adj u v ∧ (u ∈ U ∧ v ∈ U) then 1 else 0 := by
      have hs : ∀ u : V, (if u ∈ U then (U.filter (G.Adj u)).card else 0) =
          ∑ v : V, if G.Adj u v ∧ (u ∈ U ∧ v ∈ U) then 1 else 0 := by
        intro u
        by_cases hu : u ∈ U
        · rw [if_pos hu, Finset.card_eq_sum_ones, Finset.sum_filter]
          calc ∑ v ∈ U, (if G.Adj u v then 1 else 0)
              = ∑ v : V, if v ∈ U then (if G.Adj u v then 1 else 0) else 0 := by
                  symm; rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
            _ = ∑ v : V, if G.Adj u v ∧ u ∈ U ∧ v ∈ U then 1 else 0 :=
                Finset.sum_congr rfl fun v _ => by by_cases hv : v ∈ U <;> simp [hu, hv]
        · rw [if_neg hu]; simp [hu]
      calc ∑ u ∈ U, (U.filter (G.Adj u)).card
          = ∑ u : V, if u ∈ U then (U.filter (G.Adj u)).card else 0 := by
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        _ = ∑ u : V, ∑ v : V, if G.Adj u v ∧ (u ∈ U ∧ v ∈ U) then 1 else 0 :=
            Finset.sum_congr rfl fun u _ => hs u
    have h2 : (∑ u : V, ∑ v : V, if G.Adj u v ∧ (u ∈ U ∧ v ∈ U) then 1 else 0) = 2 * eU := by
      convert sum_adj_filter_eq_twice_card G (fun x y => x ∈ U ∧ y ∈ U)
        (fun _ _ h => ⟨h.2, h.1⟩) (fun e => ∀ x ∈ e, x ∈ U)
        (fun x y => by
          simp only [Sym2.mem_iff]
          constructor
          · intro h; exact ⟨h x (Or.inl rfl), h y (Or.inr rfl)⟩
          · rintro ⟨hx, hy⟩ z (rfl | rfl) <;> assumption)
    exact h1.trans h2
  have hpair_le : ∀ u ∈ U, ∀ v ∈ U, G.Adj u v →
      (U.filter (G.Adj u)).card + (U.filter (G.Adj v)).card ≤ U.card := by
    intro u hu v hv huv
    have hdisj : Disjoint (U.filter (G.Adj u)) (U.filter (G.Adj v)) := by
      rw [Finset.disjoint_left]
      intro w hwu hwv
      exact tri hG huv (Finset.mem_filter.mp hwu).2 (Finset.mem_filter.mp hwv).2
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have hsum_pair : ∑ u ∈ U, ∑ v ∈ U, (if G.Adj u v then
      (U.filter (G.Adj u)).card + (U.filter (G.Adj v)).card else 0) ≤
      ∑ u ∈ U, ∑ v ∈ U, (if G.Adj u v then U.card else 0) :=
    Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => by
      by_cases huv : G.Adj u v
      · simp [huv, hpair_le u hu v hv huv]
      · simp [huv]
  have hL : ∑ u ∈ U, ∑ v ∈ U, (if G.Adj u v then
      (U.filter (G.Adj u)).card + (U.filter (G.Adj v)).card else 0) =
      2 * ∑ u ∈ U, (U.filter (G.Adj u)).card ^ 2 := by
    have hs1 : ∑ u ∈ U, ∑ v ∈ U, (if G.Adj u v then
        (U.filter (G.Adj u)).card + (U.filter (G.Adj v)).card else 0) =
        (∑ u ∈ U, ∑ v ∈ U, if G.Adj u v then (U.filter (G.Adj u)).card else 0) +
        (∑ u ∈ U, ∑ v ∈ U, if G.Adj u v then (U.filter (G.Adj v)).card else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => by by_cases huv : G.Adj u v <;> simp [huv]
    have hA : ∑ u ∈ U, ∑ v ∈ U, (if G.Adj u v then (U.filter (G.Adj u)).card else 0) =
        ∑ u ∈ U, (U.filter (G.Adj u)).card ^ 2 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, sq]
    have hB : ∑ u ∈ U, ∑ v ∈ U, (if G.Adj u v then (U.filter (G.Adj v)).card else 0) =
        ∑ v ∈ U, (U.filter (G.Adj v)).card ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      have heq : ∑ u ∈ U, (if G.Adj u v then (U.filter (G.Adj v)).card else 0) =
          ∑ u ∈ U, (if G.Adj v u then (U.filter (G.Adj v)).card else 0) :=
        Finset.sum_congr rfl fun u _ => by simp only [G.adj_comm u v]
      rw [heq, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, sq]
    rw [hs1, hA, hB]; ring
  have hR : ∑ u ∈ U, ∑ v ∈ U, (if G.Adj u v then U.card else 0) = 2 * eU * U.card := by
    calc ∑ u ∈ U, ∑ v ∈ U, (if G.Adj u v then U.card else 0)
        = ∑ u ∈ U, (U.filter (G.Adj u)).card * U.card := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      _ = (∑ u ∈ U, (U.filter (G.Adj u)).card) * U.card := by rw [Finset.sum_mul]
      _ = 2 * eU * U.card := by rw [hdeg_sum]
  rw [hL, hR] at hsum_pair
  have hsq_sum : (2 * eU) ^ 2 ≤ U.card * ∑ u ∈ U, (U.filter (G.Adj u)).card ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := U) (f := fun u => (U.filter (G.Adj u)).card)
    rwa [hdeg_sum] at this
  have h4 : (2 * eU) ^ 2 ≤ U.card * (eU * U.card) := by nlinarith
  rcases Nat.eq_zero_or_pos eU with he0 | hepos
  · simp [he0]
  · nlinarith

-- =====================================================================
-- SUBCASE 1: alpha(G) >= 2.95 n  (59 * n <= 20 * |I|)
-- =====================================================================

lemma indep_295_contra_int (n u eU P : ℤ)
    (hn : 1 ≤ n) (hu_lo : 2 * n < u) (hu_hi : 20 * u ≤ 41 * n)
    (he_lo : n ^ 2 < eU) (_he_hi : 4 * eU ≤ u ^ 2)
    (hP_lo : 4 * eU ^ 2 ≤ u ^ 2 * P) (_hP_hi : P ≤ eU)
    (hcontra : 4 * (n ^ 2 - (eU - P)) ^ 2 < (5 * n - u) ^ 2 * (u ^ 2 - 4 * P)) :
    False := by
  have hu0 : 0 < u := by omega
  have hstep : 4 * n ^ 4 ≤ u ^ 2 * (n ^ 2 - eU + P) := by
    have hdiff : u ^ 2 * n ^ 2 - u ^ 2 * eU + 4 * eU ^ 2 - 4 * n ^ 4 =
        (eU - n ^ 2) * (4 * eU + 4 * n ^ 2 - u ^ 2) := by ring
    have hfac1 : 0 < eU - n ^ 2 := by omega
    have hfac2 : 0 ≤ 4 * eU + 4 * n ^ 2 - u ^ 2 := by nlinarith
    have hsq : 0 ≤ (eU - n ^ 2) * (4 * eU + 4 * n ^ 2 - u ^ 2) := mul_nonneg hfac1.le hfac2
    linarith
  have hLHS_ge : 64 * n ^ 8 ≤ 4 * u ^ 4 * (n ^ 2 - (eU - P)) ^ 2 := by
    have hsq1 : (4 * n ^ 4) ^ 2 ≤ (u ^ 2 * (n ^ 2 - eU + P)) ^ 2 := by
      have hn4 : (0 : ℤ) ≤ 4 * n ^ 4 := by positivity
      exact pow_le_pow_left₀ hn4 hstep 2
    have hid : (n ^ 2 - (eU - P)) = n ^ 2 - eU + P := by ring
    rw [hid]
    calc 64 * n ^ 8 = 4 * (4 * n ^ 4) ^ 2 := by ring
      _ ≤ 4 * (u ^ 2 * (n ^ 2 - eU + P)) ^ 2 := mul_le_mul_of_nonneg_left hsq1 (by positivity)
      _ = 4 * u ^ 4 * (n ^ 2 - eU + P) ^ 2 := by ring
  have hRHS_le1 : u ^ 4 * (5 * n - u) ^ 2 * (u ^ 2 - 4 * P) ≤
      u ^ 2 * (5 * n - u) ^ 2 * (u ^ 4 - 16 * n ^ 4) := by
    have h1 : u ^ 4 - 4 * u ^ 2 * P ≤ u ^ 4 - 16 * eU ^ 2 := by linarith
    have h2 : u ^ 4 - 16 * eU ^ 2 ≤ u ^ 4 - 16 * n ^ 4 := by nlinarith
    have hpre : u ^ 2 * (5 * n - u) ^ 2 ≥ 0 := by positivity
    calc u ^ 4 * (5 * n - u) ^ 2 * (u ^ 2 - 4 * P)
        = u ^ 2 * (5 * n - u) ^ 2 * (u ^ 4 - 4 * u ^ 2 * P) := by ring
      _ ≤ u ^ 2 * (5 * n - u) ^ 2 * (u ^ 4 - 16 * n ^ 4) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) hpre
  have hua_le : 400 * (u * (5 * n - u)) ≤ 2419 * n ^ 2 := by
    have hid : 2419 * n ^ 2 - 400 * (u * (5 * n - u)) =
        (41 * n - 20 * u) * (59 * n - 20 * u) := by ring
    have hp : 0 ≤ (41 * n - 20 * u) * (59 * n - 20 * u) :=
      mul_nonneg (by omega) (by omega)
    linarith
  have hu4_le : 160000 * (u ^ 4 - 16 * n ^ 4) ≤ 265761 * n ^ 4 := by
    have hpow4 : (20 * u) ^ 4 ≤ (41 * n) ^ 4 := by
      exact pow_le_pow_left₀ (by positivity) hu_hi 4
    linarith [hpow4]
  have hu4_nonneg : 0 ≤ u ^ 4 - 16 * n ^ 4 := by
    have : (2 * n) ^ 4 ≤ u ^ 4 := pow_le_pow_left₀ (by positivity) hu_lo.le 4
    linarith
  have hRHS_final : 25600000000 * (u ^ 4 * (5 * n - u) ^ 2 * (u ^ 2 - 4 * P)) ≤
      1555116702921 * n ^ 8 := by
    have hua_sq : (400 * (u * (5 * n - u))) ^ 2 ≤ (2419 * n ^ 2) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (by positivity) (mul_nonneg hu0.le (by omega))) hua_le 2
    have hmul : (400 * (u * (5 * n - u))) ^ 2 * (160000 * (u ^ 4 - 16 * n ^ 4)) ≤
        (2419 * n ^ 2) ^ 2 * (265761 * n ^ 4) :=
      mul_le_mul hua_sq hu4_le (by positivity) (by positivity)
    calc 25600000000 * (u ^ 4 * (5 * n - u) ^ 2 * (u ^ 2 - 4 * P))
        ≤ 25600000000 * (u ^ 2 * (5 * n - u) ^ 2 * (u ^ 4 - 16 * n ^ 4)) := by
          exact mul_le_mul_of_nonneg_left hRHS_le1 (by positivity)
      _ = (400 * (u * (5 * n - u))) ^ 2 * (160000 * (u ^ 4 - 16 * n ^ 4)) := by ring
      _ ≤ (2419 * n ^ 2) ^ 2 * (265761 * n ^ 4) := hmul
      _ = 1555116702921 * n ^ 8 := by ring
  have hlt : u ^ 4 * (4 * (n ^ 2 - (eU - P)) ^ 2) <
      u ^ 4 * ((5 * n - u) ^ 2 * (u ^ 2 - 4 * P)) :=
    mul_lt_mul_of_pos_left hcontra (by positivity)
  have hn8 : 0 < n ^ 8 := by positivity
  linarith

lemma hmU_lt_int (n u eU P : ℤ) (hn : 1 ≤ n) (hu0 : 0 ≤ u) (hu_hi : 20 * u ≤ 41 * n)
    (he_lo : n ^ 2 < eU) (hP_lo : 4 * eU ^ 2 ≤ u ^ 2 * P) :
    eU - P < n ^ 2 := by
  have hstep : 4 * n ^ 4 ≤ u ^ 2 * (n ^ 2 - eU + P) := by
    have hdiff : u ^ 2 * n ^ 2 - u ^ 2 * eU + 4 * eU ^ 2 - 4 * n ^ 4 =
        (eU - n ^ 2) * (4 * eU + 4 * n ^ 2 - u ^ 2) := by ring
    have hf1 : 0 < eU - n ^ 2 := by omega
    have hsq : (20 * u) ^ 2 ≤ (41 * n) ^ 2 := pow_le_pow_left₀ (by omega) hu_hi 2
    have hu2 : u ^ 2 ≤ 8 * n ^ 2 := by nlinarith
    have hf2 : 0 ≤ 4 * eU + 4 * n ^ 2 - u ^ 2 := by omega
    nlinarith [mul_nonneg hf1.le hf2]
  by_contra hle
  have hnonpos : n ^ 2 - eU + P ≤ 0 := by omega
  have hmul : u ^ 2 * (n ^ 2 - eU + P) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg u) hnonpos
  have hpos : (0 : ℤ) < 4 * n ^ 4 := by positivity
  linarith

theorem indep_cut_295 {n : ℕ} {V : Type} [Fintype V] (hcard : Fintype.card V = 5 * n)
    (G : SimpleGraph V) (hG : G.CliqueFree 3)
    (I : Finset V) (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) (hsize : 59 * n ≤ 20 * I.card) :
    ∃ S : Finset V,
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card ≤ n ^ 2 := by
  classical
  let U := (univ : Finset V) \ I
  set eU := (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ U)).card
  by_cases hbase : eU ≤ n ^ 2
  · refine ⟨I, ?_⟩
    have heq : G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ I ↔ y ∈ I)) =
        (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ U)) := by
      ext e
      induction e using Sym2.ind with
      | h x y =>
        simp only [Finset.mem_filter, Sym2.mem_iff, forall_eq_or_imp, forall_eq,
          U, Finset.mem_sdiff, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨he, hxy⟩
          rw [mem_edgeFinset] at he
          refine ⟨mem_edgeFinset.2 he, ?_, ?_⟩
          · intro hxI
            have hy : y ∈ I := hxy.1.1 hxI
            exact hI x hxI y hy he
          · intro hyI
            have hx : x ∈ I := hxy.1.2 hyI
            exact hI x hx y hyI he
        · rintro ⟨he, hn1, hn2⟩
          exact ⟨he, by tauto⟩
    rw [heq]; exact hbase
  have heU_gt : n ^ 2 < eU := Nat.lt_of_not_le hbase
  have hmantel := mantel_subset G hG U
  change 4 * eU ≤ U.card ^ 2 at hmantel
  have hU_card : U.card + I.card = 5 * n := by
    rw [← hcard]; exact Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I)
  have hU_hi : 20 * U.card ≤ 41 * n := by omega
  have hU_lo : 2 * n < U.card := by
    by_contra hle
    have hsq : U.card ^ 2 ≤ (2 * n) ^ 2 := Nat.pow_le_pow_left (not_lt.1 hle) 2
    nlinarith
  have hn : 1 ≤ n := by
    by_contra hn0
    have hz : n = 0 := by omega
    rw [hz] at hU_hi; omega
  let d_U (w : V) : ℕ := (U.filter (G.Adj w)).card
  let P_U (v : V) : ℕ := ∑ w ∈ U.filter (G.Adj v), d_U w
  have hsum_dU : ∑ w ∈ U, d_U w = 2 * eU := by
    have h1 : (∑ w ∈ U, d_U w) =
        ∑ w : V, ∑ z : V, if G.Adj w z ∧ (w ∈ U ∧ z ∈ U) then 1 else 0 := by
      have hs : ∀ w : V, (if w ∈ U then d_U w else 0) =
          ∑ z : V, if G.Adj w z ∧ (w ∈ U ∧ z ∈ U) then 1 else 0 := by
        intro w
        by_cases hw : w ∈ U
        · rw [if_pos hw]
          dsimp only [d_U]
          rw [Finset.card_eq_sum_ones, Finset.sum_filter]
          calc ∑ z ∈ U, (if G.Adj w z then 1 else 0)
              = ∑ z : V, if z ∈ U then (if G.Adj w z then 1 else 0) else 0 := by
                  symm; rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
            _ = ∑ z : V, if G.Adj w z ∧ w ∈ U ∧ z ∈ U then 1 else 0 :=
                Finset.sum_congr rfl fun z _ => by by_cases hz : z ∈ U <;> simp [hw, hz]
        · rw [if_neg hw]; simp [hw]
      calc ∑ w ∈ U, d_U w
          = ∑ w : V, if w ∈ U then d_U w else 0 := by
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        _ = ∑ w : V, ∑ z : V, if G.Adj w z ∧ (w ∈ U ∧ z ∈ U) then 1 else 0 :=
            Finset.sum_congr rfl fun w _ => hs w
    have h2 : (∑ w : V, ∑ z : V, if G.Adj w z ∧ (w ∈ U ∧ z ∈ U) then 1 else 0) = 2 * eU := by
      convert sum_adj_filter_eq_twice_card G (fun x y => x ∈ U ∧ y ∈ U)
        (fun _ _ h => ⟨h.2, h.1⟩) (fun e => ∀ x ∈ e, x ∈ U)
        (fun x y => by
          simp only [Sym2.mem_iff]
          constructor
          · intro h; exact ⟨h x (Or.inl rfl), h y (Or.inr rfl)⟩
          · rintro ⟨hx, hy⟩ z (rfl | rfl) <;> assumption)
    exact h1.trans h2
  have hsum_PU : ∑ v ∈ U, P_U v = ∑ w ∈ U, d_U w ^ 2 := by
    calc ∑ v ∈ U, P_U v
        = ∑ v ∈ U, ∑ w ∈ U, if G.Adj v w then d_U w else 0 := by
          refine Finset.sum_congr rfl fun v _ => ?_
          dsimp only [P_U]
          rw [Finset.sum_filter]
      _ = ∑ w ∈ U, ∑ v ∈ U, if G.Adj w v then d_U w else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => by
            simp only [G.adj_comm v w]
      _ = ∑ w ∈ U, d_U w ^ 2 := by
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, sq]
  have hU_ne : U.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨v, hvU, hvmax⟩ := Finset.exists_max_image U P_U hU_ne
  set P := P_U v
  have hP_cs : 4 * eU ^ 2 ≤ U.card ^ 2 * P := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := U) (f := d_U)
    rw [hsum_dU, ← hsum_PU] at hcs
    have hle : ∑ w ∈ U, P_U w ≤ U.card * P := by
      calc ∑ w ∈ U, P_U w ≤ ∑ _w ∈ U, P := Finset.sum_le_sum fun w hw => hvmax w hw
        _ = U.card * P := by rw [Finset.sum_const, smul_eq_mul]
    calc 4 * eU ^ 2 = (2 * eU) ^ 2 := by ring
      _ ≤ U.card * ∑ w ∈ U, P_U w := hcs
      _ ≤ U.card * (U.card * P) := Nat.mul_le_mul_left _ hle
      _ = U.card ^ 2 * P := by ring
  let A := U.filter (G.Adj v)
  let B := U \ A
  have hA_sub : A ⊆ U := Finset.filter_subset _ _
  have hAB_disj : Disjoint A B := disjoint_sdiff_self_right
  have hAB_union : A ∪ B = U := Finset.union_sdiff_of_subset hA_sub
  have hA_indep : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y := fun x hx y hy hxy =>
    tri hG (Finset.mem_filter.1 hx).2 (Finset.mem_filter.1 hy).2 hxy
  have hP_eq : (G.edgeFinset.filter (fun e => ∃ w ∈ A, ∃ z ∈ B, e = s(w, z))).card = P := by
    have hstep : P = ∑ w ∈ A, (B.filter (G.Adj w)).card := by
      refine Finset.sum_congr rfl fun w hw => ?_
      dsimp only [d_U]
      congr 1; ext z
      simp only [Finset.mem_filter, B, Finset.mem_sdiff]
      exact ⟨fun ⟨hzU, hwz⟩ => ⟨⟨hzU, fun hzA => hA_indep w hw z hzA hwz⟩, hwz⟩,
        fun ⟨⟨hzU, _⟩, hwz⟩ => ⟨hzU, hwz⟩⟩
    rw [hstep]
    have hprod_eq : (∑ w ∈ A, (B.filter (G.Adj w)).card) =
        ((A ×ˢ B).filter (fun p => G.Adj p.1 p.2)).card := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun w _ => Finset.card_filter _ _
    rw [hprod_eq]
    symm
    refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product] at hp
      rw [Finset.mem_filter, mem_edgeFinset]
      exact ⟨hp.2, p.1, hp.1.1, p.2, hp.1.2, rfl⟩
    · intro p1 hp1 p2 hp2 heq
      rw [Finset.mem_filter, Finset.mem_product] at hp1 hp2
      rcases Sym2.eq_iff.1 heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · exfalso; exact Finset.disjoint_left.1 hAB_disj hp1.1.1 (h1 ▸ hp2.1.2)
    · intro e he
      rw [Finset.mem_filter] at he
      obtain ⟨w, hwA, z, hzB, hsu⟩ := he.2
      have hadj : G.Adj w z := by
        have h1 : e ∈ G.edgeSet := mem_edgeFinset.1 he.1
        rwa [hsu] at h1
      exact ⟨(w, z), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hwA, hzB⟩, hadj⟩, hsu.symm⟩
  have hU_split : eU = P + (G.edgeFinset.filter (fun e => ∀ z ∈ e, z ∈ B)).card := by
    have heq : G.edgeFinset.filter (fun e => ∀ z ∈ e, z ∈ U) =
        G.edgeFinset.filter (fun e => ∃ w ∈ A, ∃ z ∈ B, e = s(w, z)) ∪
        G.edgeFinset.filter (fun e => ∀ z ∈ e, z ∈ B) := by
      ext e
      induction e using Sym2.ind with
      | h x y =>
        simp only [Finset.mem_filter, Finset.mem_union, Sym2.mem_iff, forall_eq_or_imp, forall_eq]
        constructor
        · rintro ⟨he, hxU, hyU⟩
          have hadj : G.Adj x y := mem_edgeFinset.1 he
          rw [← hAB_union, Finset.mem_union] at hxU hyU
          rcases hxU with hxA | hxB <;> rcases hyU with hyA | hyB
          · exact (hA_indep x hxA y hyA hadj).elim
          · exact Or.inl ⟨he, x, hxA, y, hyB, rfl⟩
          · exact Or.inl ⟨he, y, hyA, x, hxB, Sym2.eq_swap⟩
          · exact Or.inr ⟨he, hxB, hyB⟩
        · rintro (⟨he, w, hwA, z, hzB, hsu⟩ | ⟨he, hxB, hyB⟩)
          · rcases Sym2.eq_iff.1 hsu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨he, hA_sub hwA, (Finset.mem_sdiff.1 hzB).1⟩
            · exact ⟨he, (Finset.mem_sdiff.1 hzB).1, hA_sub hwA⟩
          · exact ⟨he, (Finset.mem_sdiff.1 hxB).1, (Finset.mem_sdiff.1 hyB).1⟩
    have hdj : Disjoint (G.edgeFinset.filter (fun e => ∃ w ∈ A, ∃ z ∈ B, e = s(w, z)))
        (G.edgeFinset.filter (fun e => ∀ z ∈ e, z ∈ B)) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      rw [Finset.mem_filter] at h1 h2
      obtain ⟨w, hwA, z, _, hsu⟩ := h1.2
      exact Finset.disjoint_left.1 hAB_disj hwA (h2.2 w (hsu ▸ Sym2.mem_iff.2 (Or.inl rfl)))
    show (G.edgeFinset.filter (fun e => ∀ z ∈ e, z ∈ U)).card =
        P + (G.edgeFinset.filter (fun e => ∀ z ∈ e, z ∈ B)).card
    rw [heq, Finset.card_union_of_disjoint hdj, hP_eq]
  have hP_le : P ≤ eU := by omega
  set m_U := eU - P
  let S := A ∪ I.filter (fun x => (A.filter (G.Adj x)).card ≤ (B.filter (G.Adj x)).card)
  by_contra hcut
  have hno_cut : n ^ 2 < (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card := by
    by_contra hle; exact hcut ⟨S, not_lt.1 hle⟩
  have hI_disj_U : Disjoint I U := disjoint_sdiff_self_right
  have hS_split : (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card =
      m_U + (G.edgeFinset.filter (fun e => ∃ x ∈ I, ∃ z ∈ U, e = s(x, z) ∧ (x ∈ S ↔ z ∈ S))).card := by
    have heq : G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S)) =
        G.edgeFinset.filter (fun e => ∀ z ∈ e, z ∈ B) ∪
        G.edgeFinset.filter (fun e => ∃ x ∈ I, ∃ z ∈ U, e = s(x, z) ∧ (x ∈ S ↔ z ∈ S)) := by
      ext e
      induction e using Sym2.ind with
      | h x y =>
        simp only [Finset.mem_filter, Finset.mem_union]
        rw [same_mk]
        simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq]
        have hS_U : ∀ u ∈ U, (u ∈ S ↔ u ∈ A) := by
          intro u huU
          have hnI : u ∉ I := fun h => Finset.disjoint_left.1 hI_disj_U h huU
          simp [S, hnI]
        constructor
        · rintro ⟨he, hxy⟩
          have hadj : G.Adj x y := mem_edgeFinset.1 he
          by_cases hxI : x ∈ I <;> by_cases hyI : y ∈ I
          · exact (hI x hxI y hyI hadj).elim
          · have hyU : y ∈ U := Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hyI⟩
            exact Or.inr ⟨he, x, hxI, y, hyU, rfl, hxy⟩
          · have hxU : x ∈ U := Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hxI⟩
            exact Or.inr ⟨he, y, hyI, x, hxU, Sym2.eq_swap, hxy.symm⟩
          · have hxU : x ∈ U := Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hxI⟩
            have hyU : y ∈ U := Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hyI⟩
            rw [hS_U x hxU, hS_U y hyU] at hxy
            by_cases hxA : x ∈ A
            · have hyA : y ∈ A := hxy.1 hxA
              exact (hA_indep x hxA y hyA hadj).elim
            · have hyB : y ∈ B := Finset.mem_sdiff.2 ⟨hyU, fun hyA => hxA (hxy.2 hyA)⟩
              exact Or.inl ⟨he, Finset.mem_sdiff.2 ⟨hxU, hxA⟩, hyB⟩
        · rintro (⟨he, hxB, hyB⟩ | ⟨he, x', hx'I, z', hz'U, hsu, hs⟩)
          · refine ⟨he, ?_⟩
            rw [hS_U x (Finset.mem_sdiff.1 hxB).1, hS_U y (Finset.mem_sdiff.1 hyB).1]
            have h1 := (Finset.mem_sdiff.1 hxB).2
            have h2 := (Finset.mem_sdiff.1 hyB).2
            tauto
          · rcases Sym2.eq_iff.1 hsu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨he, hs⟩
            · exact ⟨he, hs.symm⟩
    have hdj : Disjoint (G.edgeFinset.filter (fun e => ∀ z ∈ e, z ∈ B))
        (G.edgeFinset.filter (fun e => ∃ x ∈ I, ∃ z ∈ U, e = s(x, z) ∧ (x ∈ S ↔ z ∈ S))) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      rw [Finset.mem_filter] at h1 h2
      obtain ⟨x, hxI, _, _, hsu, _⟩ := h2.2
      have hxB := h1.2 x (hsu ▸ Sym2.mem_iff.2 (Or.inl rfl))
      exact Finset.disjoint_left.1 hI_disj_U hxI (Finset.mem_sdiff.1 hxB).1
    rw [heq, Finset.card_union_of_disjoint hdj]
    have hm_eq : (G.edgeFinset.filter (fun e => ∀ z ∈ e, z ∈ B)).card = m_U := by omega
    rw [hm_eq]
  have hIU_eq : (G.edgeFinset.filter (fun e => ∃ x ∈ I, ∃ z ∈ U, e = s(x, z) ∧ (x ∈ S ↔ z ∈ S))).card =
      ∑ x ∈ I, min (A.filter (G.Adj x)).card (B.filter (G.Adj x)).card := by
    have hsum_eq : ∑ x ∈ I, min (A.filter (G.Adj x)).card (B.filter (G.Adj x)).card =
        ∑ x ∈ I, (U.filter (fun z => G.Adj x z ∧ (x ∈ S ↔ z ∈ S))).card := by
      refine Finset.sum_congr rfl fun x hxI => ?_
      have hnU : x ∉ U := fun h => Finset.disjoint_left.1 hI_disj_U hxI h
      have hS_U : ∀ z ∈ U, (z ∈ S ↔ z ∈ A) := fun z hzU => by
        have hnI : z ∉ I := fun h => Finset.disjoint_left.1 hI_disj_U h hzU
        simp [S, hnI]
      by_cases hle : (A.filter (G.Adj x)).card ≤ (B.filter (G.Adj x)).card
      · have hxS : x ∈ S := Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hxI, hle⟩)
        rw [min_eq_left hle]
        congr 1; ext z
        simp only [Finset.mem_filter]
        exact ⟨fun ⟨hzA, hxz⟩ => ⟨hA_sub hzA, hxz, ⟨fun _ => (hS_U z (hA_sub hzA)).2 hzA, fun _ => hxS⟩⟩,
          fun ⟨hzU, hxz, hs⟩ => ⟨(hS_U z hzU).1 (hs.1 hxS), hxz⟩⟩
      · have hlt : (B.filter (G.Adj x)).card < (A.filter (G.Adj x)).card := not_le.1 hle
        have hxS : x ∉ S := by
          simp only [S, Finset.mem_union, Finset.mem_filter]
          rintro (hxA | ⟨_, hxle⟩)
          · exact hnU (hA_sub hxA)
          · exact hle hxle
        rw [min_eq_right hlt.le]
        congr 1; ext z
        simp only [Finset.mem_filter]
        exact ⟨fun ⟨hzB, hxz⟩ => ⟨(Finset.mem_sdiff.1 hzB).1, hxz,
            ⟨fun h => (hxS h).elim, fun hzS => ((Finset.mem_sdiff.1 hzB).2
              ((hS_U z (Finset.mem_sdiff.1 hzB).1).1 hzS)).elim⟩⟩,
          fun ⟨hzU, hxz, hs⟩ => ⟨Finset.mem_sdiff.2 ⟨hzU, fun hzA =>
            hxS (hs.2 ((hS_U z hzU).2 hzA))⟩, hxz⟩⟩
    rw [hsum_eq]
    have hprod_IU : (∑ x ∈ I, (U.filter (fun z => G.Adj x z ∧ (x ∈ S ↔ z ∈ S))).card) =
        ((I ×ˢ U).filter (fun p => G.Adj p.1 p.2 ∧ (p.1 ∈ S ↔ p.2 ∈ S))).card := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun x _ => Finset.card_filter _ _
    rw [hprod_IU]
    symm
    refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product] at hp
      rw [Finset.mem_filter, mem_edgeFinset]
      exact ⟨hp.2.1, p.1, hp.1.1, p.2, hp.1.2, rfl, hp.2.2⟩
    · intro p1 hp1 p2 hp2 heq
      rw [Finset.mem_filter, Finset.mem_product] at hp1 hp2
      rcases Sym2.eq_iff.1 heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · exfalso; exact Finset.disjoint_left.1 hI_disj_U hp1.1.1 (h1 ▸ hp2.1.2)
    · intro e he
      rw [Finset.mem_filter] at he
      obtain ⟨x, hxI, z, hzU, hsu, hs⟩ := he.2
      have hadj : G.Adj x z := by
        have h1 : e ∈ G.edgeSet := mem_edgeFinset.1 he.1
        rwa [hsu] at h1
      exact ⟨(x, z), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hxI, hzU⟩, hadj, hs⟩, hsu.symm⟩
  have hP_good_eq : ((A ×ˢ B).filter (fun p => G.Adj p.1 p.2)).card = P := by
    rw [← hP_eq]
    refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product] at hp
      rw [Finset.mem_filter, mem_edgeFinset]
      exact ⟨hp.2, p.1, hp.1.1, p.2, hp.1.2, rfl⟩
    · intro p1 hp1 p2 hp2 heq
      rw [Finset.mem_filter, Finset.mem_product] at hp1 hp2
      rcases Sym2.eq_iff.1 heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · exfalso; exact Finset.disjoint_left.1 hAB_disj hp1.1.1 (h1 ▸ hp2.1.2)
    · intro e he
      rw [Finset.mem_filter] at he
      obtain ⟨w, hwA, z, hzB, hsu⟩ := he.2
      have hadj : G.Adj w z := by
        have h1 : e ∈ G.edgeSet := mem_edgeFinset.1 he.1
        rwa [hsu] at h1
      exact ⟨(w, z), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hwA, hzB⟩, hadj⟩, hsu.symm⟩
  have h4AB_le : 4 * A.card * B.card ≤ U.card ^ 2 := by
    have hadd : A.card + B.card = U.card := by
      rw [← Finset.card_union_of_disjoint hAB_disj, hAB_union]
    have : 4 * A.card * B.card ≤ (A.card + B.card) ^ 2 := by
      have : ((A.card : ℤ) - B.card) ^ 2 ≥ 0 := sq_nonneg _
      have hz : 4 * (A.card : ℤ) * B.card ≤ (A.card + B.card) ^ 2 := by linarith
      exact_mod_cast hz
    rwa [hadd] at this
  have h4P_le : 4 * P ≤ U.card ^ 2 := by
    have : P ≤ A.card * B.card := by
      rw [← hP_good_eq, ← Finset.card_product]
      exact Finset.card_le_card (Finset.filter_subset _ _)
    omega
  have hx_bound : ∀ x ∈ I, 4 * (min (A.filter (G.Adj x)).card (B.filter (G.Adj x)).card) ^ 2 ≤
      U.card ^ 2 - 4 * P := by
    intro x _
    have hsplit : ((A ×ˢ B).filter (fun p => G.Adj p.1 p.2)).card +
        ((A ×ˢ B).filter (fun p => ¬ G.Adj p.1 p.2)).card = A.card * B.card := by
      rw [Finset.card_filter_add_card_filter_not, Finset.card_product]
    have hsub : (A.filter (G.Adj x)) ×ˢ (B.filter (G.Adj x)) ⊆
        (A ×ˢ B).filter (fun p => ¬ G.Adj p.1 p.2) := by
      intro p hp
      rcases Finset.mem_product.1 hp with ⟨hp1, hp2⟩
      rw [Finset.mem_filter] at hp1 hp2
      rw [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hp1.1, hp2.1⟩, fun hadj => tri hG hp1.2 hp2.2 hadj⟩
    have hprod : (A.filter (G.Adj x)).card * (B.filter (G.Adj x)).card ≤ A.card * B.card - P := by
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_product] at h1
      omega
    have hmin_sq : min (A.filter (G.Adj x)).card (B.filter (G.Adj x)).card ^ 2 ≤
        (A.filter (G.Adj x)).card * (B.filter (G.Adj x)).card := by
      rw [sq]
      exact Nat.mul_le_mul (min_le_left _ _) (min_le_right _ _)
    have h4AB' : 4 * (A.card * B.card) ≤ U.card ^ 2 := by
      simpa [Nat.mul_assoc] using h4AB_le
    have h4m : 4 * min (A.filter (G.Adj x)).card (B.filter (G.Adj x)).card ^ 2 ≤
        4 * ((A.filter (G.Adj x)).card * (B.filter (G.Adj x)).card) :=
      Nat.mul_le_mul_left 4 hmin_sq
    omega
  have hsum_min_sq : 4 * (∑ x ∈ I, min (A.filter (G.Adj x)).card (B.filter (G.Adj x)).card) ^ 2 ≤
      I.card ^ 2 * (U.card ^ 2 - 4 * P) := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := I)
      (f := fun x => min (A.filter (G.Adj x)).card (B.filter (G.Adj x)).card)
    have hsum_ub : 4 * ∑ x ∈ I, min (A.filter (G.Adj x)).card (B.filter (G.Adj x)).card ^ 2 ≤
        I.card * (U.card ^ 2 - 4 * P) := by
      rw [Finset.mul_sum]
      calc ∑ x ∈ I, 4 * min (A.filter (G.Adj x)).card (B.filter (G.Adj x)).card ^ 2
          ≤ ∑ _x ∈ I, (U.card ^ 2 - 4 * P) := Finset.sum_le_sum fun x hx => hx_bound x hx
        _ = I.card * (U.card ^ 2 - 4 * P) := by rw [Finset.sum_const, smul_eq_mul]
    calc 4 * (∑ x ∈ I, min (A.filter (G.Adj x)).card (B.filter (G.Adj x)).card) ^ 2
        ≤ I.card * (4 * ∑ x ∈ I, min (A.filter (G.Adj x)).card (B.filter (G.Adj x)).card ^ 2) := by
          linarith [Nat.mul_le_mul_left 4 hcs]
      _ ≤ I.card * (I.card * (U.card ^ 2 - 4 * P)) := Nat.mul_le_mul_left _ hsum_ub
      _ = I.card ^ 2 * (U.card ^ 2 - 4 * P) := by ring
  have hmU_lt : m_U < n ^ 2 := by
    have hltZ := hmU_lt_int n U.card eU P (by exact_mod_cast hn) (Int.natCast_nonneg _)
      (by exact_mod_cast hU_hi) (by exact_mod_cast heU_gt) (by exact_mod_cast hP_cs)
    have hmZ : (m_U : ℤ) = (eU : ℤ) - P := by
      dsimp only [m_U]; rw [Int.ofNat_sub hP_le]
    have hn2Z : ((n ^ 2 : ℕ) : ℤ) = (n : ℤ) ^ 2 := by push_cast; rfl
    omega
  have hlt_nat : 4 * (n ^ 2 - m_U) ^ 2 < I.card ^ 2 * (U.card ^ 2 - 4 * P) := by
    have hlt1 : n ^ 2 - m_U < ∑ x ∈ I, min (A.filter (G.Adj x)).card (B.filter (G.Adj x)).card := by
      omega
    have hsq1 := Nat.pow_lt_pow_left hlt1 (by decide : 2 ≠ 0)
    omega
  have hltZ : 4 * ((n : ℤ) ^ 2 - (eU - P)) ^ 2 <
      (5 * n - U.card) ^ 2 * (U.card ^ 2 - 4 * P) := by
    have haZ : (I.card : ℤ) = 5 * n - U.card := by omega
    have hmZ : ((n ^ 2 - m_U : ℕ) : ℤ) = n ^ 2 - (eU - P) := by
      rw [Int.ofNat_sub hmU_lt.le]
      dsimp only [m_U]
      rw [Int.ofNat_sub hP_le]
      push_cast
      ring
    have hU2_P : ((U.card ^ 2 - 4 * P : ℕ) : ℤ) = U.card ^ 2 - 4 * P := by
      rw [Int.ofNat_sub h4P_le]
      push_cast
      ring
    have hltZ0 : 4 * ((n ^ 2 - m_U : ℕ) : ℤ) ^ 2 < (I.card : ℤ) ^ 2 * ((U.card ^ 2 - 4 * P : ℕ) : ℤ) := by
      exact_mod_cast hlt_nat
    rw [hmZ, haZ, hU2_P] at hltZ0
    exact hltZ0
  exact indep_295_contra_int n U.card eU P (by exact_mod_cast hn) (by exact_mod_cast hU_lo)
    (by exact_mod_cast hU_hi) (by exact_mod_cast heU_gt) (by exact_mod_cast hmantel)
    (by exact_mod_cast hP_cs) (by exact_mod_cast hP_le) hltZ

-- =====================================================================
-- SUBCASE 2: HOMOMORPHISMS INTO CLEBSCH (Cl_16), PETERSEN, GROTZSCH, WAGNER A_3
-- =====================================================================

lemma clebsch_cut {n : ℕ} {V : Type} [Fintype V] (G : SimpleGraph V)
    (hE : G.edgeFinset.card ≤ 5 * n ^ 2)
    (f : V → Fin 16)
    (hf : ∀ x y, G.Adj x y → (f x).val ^^^ (f y).val = 1 ∨ (f x).val ^^^ (f y).val = 2 ∨
      (f x).val ^^^ (f y).val = 4 ∨ (f x).val ^^^ (f y).val = 8 ∨ (f x).val ^^^ (f y).val = 15) :
    ∃ S : Finset V,
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card ≤ n ^ 2 := by
  classical
  let pred (k : Fin 5) (a : Fin 16) : Prop :=
    ((if k = 0 then 0 else a.val % 2) + (if k = 1 then 0 else (a.val / 2) % 2) +
     (if k = 2 then 0 else (a.val / 4) % 2) + (if k = 3 then 0 else (a.val / 8) % 2)) % 2 = 0
  let S (k : Fin 5) : Finset V := univ.filter (fun v => pred k (f v))
  have hsum : ∑ k : Fin 5,
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S k ↔ y ∈ S k))).card =
      G.edgeFinset.card := by
    calc ∑ k : Fin 5, (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S k ↔ y ∈ S k))).card
        = ∑ k : Fin 5, ∑ e ∈ G.edgeFinset,
            if ∀ x ∈ e, ∀ y ∈ e, (x ∈ S k ↔ y ∈ S k) then 1 else 0 := by
          refine Finset.sum_congr rfl fun k _ => Finset.card_filter _ _
      _ = ∑ e ∈ G.edgeFinset, ∑ k : Fin 5,
            if ∀ x ∈ e, ∀ y ∈ e, (x ∈ S k ↔ y ∈ S k) then 1 else 0 := Finset.sum_comm
      _ = ∑ _e ∈ G.edgeFinset, 1 := by
          refine Finset.sum_congr rfl fun e he => ?_
          rw [mem_edgeFinset] at he
          induction e using Sym2.ind with
          | h u v =>
            have hcongr : ∀ k : Fin 5,
                (∀ x ∈ s(u, v), ∀ y ∈ s(u, v), (x ∈ S k ↔ y ∈ S k)) ↔
                  (pred k (f u) ↔ pred k (f v)) := by
              intro k
              rw [same_mk]
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            calc ∑ k : Fin 5, (if ∀ x ∈ s(u, v), ∀ y ∈ s(u, v), (x ∈ S k ↔ y ∈ S k) then 1 else 0)
                = ∑ k : Fin 5, (if pred k (f u) ↔ pred k (f v) then 1 else 0) :=
                  Finset.sum_congr rfl fun k _ => by simp only [hcongr k]
              _ = 1 := clebsch_five_cuts_cover (f u) (f v) (hf u v he)
      _ = G.edgeFinset.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
  by_contra hno
  push Not at hno
  have hlt : 5 * (n ^ 2 + 1) ≤ G.edgeFinset.card := by
    calc 5 * (n ^ 2 + 1) = ∑ _k : Fin 5, (n ^ 2 + 1) := by simp
      _ ≤ ∑ k : Fin 5, (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S k ↔ y ∈ S k))).card :=
          Finset.sum_le_sum fun k _ => hno (S k)
      _ = G.edgeFinset.card := hsum
  omega

lemma wagner_a3_cut {n : ℕ} {V : Type} [Fintype V] (G : SimpleGraph V)
    (hE : G.edgeFinset.card ≤ 5 * n ^ 2)
    (f : V → Fin 8) (hf : ∀ x y, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x ∨ f x + 4 = f y) :
    ∃ S : Finset V,
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card ≤ n ^ 2 := by
  classical
  let pred (k : Fin 5) (a : Fin 8) : Prop :=
    (k = 0 ∧ (a = 0 ∨ a = 1 ∨ a = 3 ∨ a = 6)) ∨
    (k = 1 ∧ (a = 1 ∨ a = 2 ∨ a = 4 ∨ a = 7)) ∨
    (k = 2 ∧ (a = 2 ∨ a = 3 ∨ a = 5 ∨ a = 0)) ∨
    (k = 3 ∧ (a = 3 ∨ a = 4 ∨ a = 6 ∨ a = 1)) ∨
    (k = 4 ∧ (a = 0 ∨ a = 2 ∨ a = 4 ∨ a = 6))
  let S (k : Fin 5) : Finset V := univ.filter (fun v => pred k (f v))
  have hsum : ∑ k : Fin 5,
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S k ↔ y ∈ S k))).card =
      G.edgeFinset.card := by
    calc ∑ k : Fin 5, (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S k ↔ y ∈ S k))).card
        = ∑ k : Fin 5, ∑ e ∈ G.edgeFinset,
            if ∀ x ∈ e, ∀ y ∈ e, (x ∈ S k ↔ y ∈ S k) then 1 else 0 := by
          refine Finset.sum_congr rfl fun k _ => Finset.card_filter _ _
      _ = ∑ e ∈ G.edgeFinset, ∑ k : Fin 5,
            if ∀ x ∈ e, ∀ y ∈ e, (x ∈ S k ↔ y ∈ S k) then 1 else 0 := Finset.sum_comm
      _ = ∑ _e ∈ G.edgeFinset, 1 := by
          refine Finset.sum_congr rfl fun e he => ?_
          rw [mem_edgeFinset] at he
          induction e using Sym2.ind with
          | h u v =>
            have hcongr : ∀ k : Fin 5,
                (∀ x ∈ s(u, v), ∀ y ∈ s(u, v), (x ∈ S k ↔ y ∈ S k)) ↔
                  (pred k (f u) ↔ pred k (f v)) := by
              intro k
              rw [same_mk]
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            calc ∑ k : Fin 5, (if ∀ x ∈ s(u, v), ∀ y ∈ s(u, v), (x ∈ S k ↔ y ∈ S k) then 1 else 0)
                = ∑ k : Fin 5, (if pred k (f u) ↔ pred k (f v) then 1 else 0) :=
                  Finset.sum_congr rfl fun k _ => by simp only [hcongr k]
              _ = 1 := wagner_five_cuts_cover (f u) (f v) (hf u v he)
      _ = G.edgeFinset.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
  by_contra hno
  push Not at hno
  have hlt : 5 * (n ^ 2 + 1) ≤ G.edgeFinset.card := by
    calc 5 * (n ^ 2 + 1) = ∑ _k : Fin 5, (n ^ 2 + 1) := by simp
      _ ≤ ∑ k : Fin 5, (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S k ↔ y ∈ S k))).card :=
          Finset.sum_le_sum fun k _ => hno (S k)
      _ = G.edgeFinset.card := hsum
  omega

-- =====================================================================
-- USER-FACING THEOREMS IN THE PUBLISHED LEAF-3 GAP [3.1075 n^2, 3.99625 n^2]
-- =====================================================================

theorem erdos23_gap_of_indep_ge_295 (n : ℕ) (V : Type) [Fintype V] (hcard : Fintype.card V = 5 * n)
    (G : SimpleGraph V) (hG : G.CliqueFree 3)
    (_hgap : 1243 * n ^ 2 ≤ 400 * G.edgeFinset.card ∧ 800 * G.edgeFinset.card ≤ 3197 * n ^ 2)
    (I : Finset V) (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) (hsize : 59 * n ≤ 20 * I.card) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ n ^ 2 := by
  obtain ⟨S, hS⟩ := indep_cut_295 hcard G hG I hI hsize
  obtain ⟨H, hle, hbip, hdiff⟩ := cut_graph G S
  exact ⟨H, hle, hbip, hdiff ▸ hS⟩

theorem erdos23_gap_of_clebsch_hom (n : ℕ) (V : Type) [Fintype V] (_hcard : Fintype.card V = 5 * n)
    (G : SimpleGraph V)
    (hgap : 1243 * n ^ 2 ≤ 400 * G.edgeFinset.card ∧ 800 * G.edgeFinset.card ≤ 3197 * n ^ 2)
    (f : V → Fin 16)
    (hf : ∀ x y, G.Adj x y → (f x).val ^^^ (f y).val = 1 ∨ (f x).val ^^^ (f y).val = 2 ∨
      (f x).val ^^^ (f y).val = 4 ∨ (f x).val ^^^ (f y).val = 8 ∨ (f x).val ^^^ (f y).val = 15) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ n ^ 2 := by
  obtain ⟨S, hS⟩ := clebsch_cut (n := n) G (by omega) f hf
  obtain ⟨H, hle, hbip, hdiff⟩ := cut_graph G S
  exact ⟨H, hle, hbip, hdiff ▸ hS⟩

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
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ n ^ 2 := by
  let mp : Fin 10 → Fin 16 := ![1, 3, 2, 6, 9, 5, 12, 10, 4, 8]
  exact erdos23_gap_of_clebsch_hom n V hcard G hgap (fun v => mp (f v))
    (fun x y hxy => petersen_embeds_clebsch (f x) (f y) (hf x y hxy))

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
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ n ^ 2 := by
  let mp : Fin 11 → Fin 16 := ![0, 1, 3, 7, 8, 9, 2, 5, 12, 15, 13]
  exact erdos23_gap_of_clebsch_hom n V hcard G hgap (fun v => mp (f v))
    (fun x y hxy => grotzsch_embeds_clebsch (f x) (f y) (hf x y hxy))

theorem erdos23_gap_of_wagner_hom (n : ℕ) (V : Type) [Fintype V] (_hcard : Fintype.card V = 5 * n)
    (G : SimpleGraph V)
    (hgap : 1243 * n ^ 2 ≤ 400 * G.edgeFinset.card ∧ 800 * G.edgeFinset.card ≤ 3197 * n ^ 2)
    (f : V → Fin 8) (hf : ∀ x y, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x ∨ f x + 4 = f y) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ n ^ 2 := by
  obtain ⟨S, hS⟩ := wagner_a3_cut (n := n) G (by omega) f hf
  obtain ⟨H, hle, hbip, hdiff⟩ := cut_graph G S
  exact ⟨H, hle, hbip, hdiff ▸ hS⟩

#print axioms erdos23_gap_of_indep_ge_295
#print axioms erdos23_gap_of_clebsch_hom
#print axioms erdos23_gap_of_petersen_hom
#print axioms erdos23_gap_of_grotzsch_hom
#print axioms erdos23_gap_of_wagner_hom

end Leaf3Subcases
