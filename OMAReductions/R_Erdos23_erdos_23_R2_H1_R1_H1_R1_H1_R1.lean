import OMAReductions.R_Erdos23_erdos_23_R2_H1_R1_H1_R1
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace OMA.R_Erdos23_erdos_23_R2_H1_R1_H1_R1_H1_R1

open SimpleGraph Finset

lemma fin5_rel_cases : ∀ i j : Fin 5,
    i + 1 = j ∨ j + 1 = i ∨ i = j ∨ j = i + 2 ∨ i = j + 2 := by decide +kernel
lemma fin5_add1_1 : ∀ i : Fin 5, (i + 1 : Fin 5) + 1 = i + 2 := by decide +kernel
lemma fin5_add2_1 : ∀ i : Fin 5, (i + 2 : Fin 5) + 1 = i + 3 := by decide +kernel
lemma fin5_add3_1 : ∀ i : Fin 5, (i + 3 : Fin 5) + 1 = i + 4 := by decide +kernel
lemma fin5_add4_1 : ∀ i : Fin 5, (i + 4 : Fin 5) + 1 = i := by decide +kernel

open scoped Classical
open OMA.R_Erdos23_erdos_23_R2 (same_mk tri)
open OMA.R_Erdos23_erdos_23_R2_H1_R1_H1_R1
  (sum_adj_filter_eq_twice_card union_neighbor_cut_eq blakley_roy_three erase_total extend_color)

def H1 : Prop :=
  ∀ (n : ℕ) (V : Type) [Fintype V], Fintype.card V = 5 * n → 2 ≤ n →
    ∀ (G : SimpleGraph V), G.CliqueFree 3 →
      (∀ L : SimpleGraph V, G ≤ L → L.CliqueFree 3 → L = G) →
      443 * n ^ 2 < 200 * G.edgeFinset.card → 2 * G.edgeFinset.card ≤ 5 * n ^ 2 →
      (∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) → I.card < 3 * n) →
      (∀ u v : V, u ≠ v → ¬ G.Adj u v → ∃ w : V, G.Adj u w ∧ G.Adj v w) →
      (∀ v : V, n ^ 2 + ∑ u ∈ G.neighborFinset v, G.degree u < G.edgeFinset.card) →
      (∀ u v : V, G.Adj u v →
        5 * n ^ 2 + 5 + ∑ a ∈ G.neighborFinset u, G.degree a + ∑ b ∈ G.neighborFinset v, G.degree b ≤
          3 * G.edgeFinset.card) →
      (∀ W1 W2 : Finset V, Disjoint W1 W2 → ∀ b1 b2 : V → Bool,
        (∀ x ∈ W1, ∀ y ∈ W1, G.Adj x y → b1 x ≠ b1 y) →
        (∀ x ∈ W2, ∀ y ∈ W2, G.Adj x y → b2 x ≠ b2 y) →
        2 * n ^ 2 + 1 + (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ W1)).card +
          (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ W2)).card < G.edgeFinset.card) →
      (∃ a b c d e : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a) →
      (¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x) →
      (¬ ∃ c : V → Fin 3, ∀ x y, G.Adj x y → c x ≠ c y) →
      ∃ S : Finset V,
        (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card ≤ n ^ 2

def H2 : Prop :=
  ∀ (n : ℕ) (V : Type) [Fintype V], Fintype.card V = 5 * n → 2 ≤ n →
    ∀ (G : SimpleGraph V), G.CliqueFree 3 →
      (∀ L : SimpleGraph V, G ≤ L → L.CliqueFree 3 → L = G) →
      5 * n ^ 2 < 2 * G.edgeFinset.card → G.edgeFinset.card ≤ 3 * n ^ 2 + 2 →
      (∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) → I.card < 3 * n) →
      (∀ u v : V, u ≠ v → ¬ G.Adj u v → ∃ w : V, G.Adj u w ∧ G.Adj v w) →
      (∀ v : V, n ^ 2 + ∑ u ∈ G.neighborFinset v, G.degree u < G.edgeFinset.card) →
      (∀ u v : V, G.Adj u v →
        5 * n ^ 2 + 5 + ∑ a ∈ G.neighborFinset u, G.degree a + ∑ b ∈ G.neighborFinset v, G.degree b ≤
          3 * G.edgeFinset.card) →
      (∀ W1 W2 : Finset V, Disjoint W1 W2 → ∀ b1 b2 : V → Bool,
        (∀ x ∈ W1, ∀ y ∈ W1, G.Adj x y → b1 x ≠ b1 y) →
        (∀ x ∈ W2, ∀ y ∈ W2, G.Adj x y → b2 x ≠ b2 y) →
        2 * n ^ 2 + 1 + (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ W1)).card +
          (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ W2)).card < G.edgeFinset.card) →
      (∃ a b c d e : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a) →
      (¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x) →
      (¬ ∃ c : V → Fin 3, ∀ x y, G.Adj x y → c x ≠ c y) →
      ∃ S : Finset V,
        (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card ≤ n ^ 2

lemma extend_disjoint_bipartite {V : Type} [Fintype V] (G : SimpleGraph V)
    (W1 W2 : Finset V) (hdisj : Disjoint W1 W2) (b1 b2 : V → Bool)
    (h1 : ∀ x ∈ W1, ∀ y ∈ W1, G.Adj x y → b1 x ≠ b1 y)
    (h2 : ∀ x ∈ W2, ∀ y ∈ W2, G.Adj x y → b2 x ≠ b2 y) :
    ∃ S : Finset V,
      2 * (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card +
        (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ W1)).card +
        (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ W2)).card ≤ G.edgeFinset.card := by
  classical
  let w (i j : V) : ℕ := if G.Adj i j then 1 else 0
  have sym (i j : V) : w i j = w j i := by simp only [w, G.adj_comm i j]
  have diag (i : V) : w i i = 0 := by simp [w]
  let edges (T : Finset V) := ∑ i ∈ T, ∑ j ∈ T, w i j
  let cost (T : Finset V) (f : V → Bool) := ∑ i ∈ T, ∑ j ∈ T, if f i = f j then w i j else 0
  let U := W1 ∪ W2
  let f1 (x : V) : Bool := if x ∈ W1 then b1 x else b2 x
  let f2 (x : V) : Bool := if x ∈ W1 then b1 x else !b2 x
  have hpoint (i : V) (hi : i ∈ U) (j : V) (hj : j ∈ U) :
      (if f1 i = f1 j then w i j else 0) + (if f2 i = f2 j then w i j else 0) +
        (if i ∈ W1 ∧ j ∈ W1 then w i j else 0) + (if i ∈ W2 ∧ j ∈ W2 then w i j else 0) = w i j := by
    by_cases hij : G.Adj i j
    · have hw : w i j = 1 := if_pos hij
      have hi_disj : ¬ (i ∈ W1 ∧ i ∈ W2) := fun h => Finset.disjoint_left.1 hdisj h.1 h.2
      have hj_disj : ¬ (j ∈ W1 ∧ j ∈ W2) := fun h => Finset.disjoint_left.1 hdisj h.1 h.2
      rcases Finset.mem_union.1 hi with hi1 | hi2 <;> rcases Finset.mem_union.1 hj with hj1 | hj2
      · have hb : b1 i ≠ b1 j := h1 i hi1 j hj1 hij
        simp [f1, f2, hi1, hj1, hb, hw, show i ∉ W2 from fun h => hi_disj ⟨hi1, h⟩]
      · have hi2' : i ∉ W2 := fun h => hi_disj ⟨hi1, h⟩
        have hj1' : j ∉ W1 := fun h => hj_disj ⟨h, hj2⟩
        cases hb1 : b1 i <;> cases hb2 : b2 j <;> simp [f1, f2, hi1, hj2, hi2', hj1', hb1, hb2, hw]
      · have hi1' : i ∉ W1 := fun h => hi_disj ⟨h, hi2⟩
        have hj2' : j ∉ W2 := fun h => hj_disj ⟨hj1, h⟩
        cases hb2 : b2 i <;> cases hb1 : b1 j <;> simp [f1, f2, hi2, hj1, hi1', hj2', hb1, hb2, hw]
      · have hi1' : i ∉ W1 := fun h => hi_disj ⟨h, hi2⟩
        have hj1' : j ∉ W1 := fun h => hj_disj ⟨h, hj2⟩
        have hb : b2 i ≠ b2 j := h2 i hi2 j hj2 hij
        have hnb : (!b2 i) ≠ (!b2 j) := by simp [hb]
        simp [f1, f2, hi2, hj2, hi1', hj1', hb, hnb, hw]
    · simp [w, hij]
  have hU_sum : cost U f1 + cost U f2 + edges W1 + edges W2 = edges U := by
    have he1 : edges W1 = ∑ i ∈ U, ∑ j ∈ U, (if i ∈ W1 ∧ j ∈ W1 then w i j else 0) := by
      calc edges W1 = ∑ i ∈ U, if i ∈ W1 then ∑ j ∈ U, if j ∈ W1 then w i j else 0 else 0 := by
            simp_rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]
            have hi1 : U ∩ W1 = W1 := Finset.inter_eq_right.2 (Finset.subset_union_left)
            rw [hi1]
        _ = ∑ i ∈ U, ∑ j ∈ U, (if i ∈ W1 ∧ j ∈ W1 then w i j else 0) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hi : i ∈ W1
            · rw [if_pos hi]
              refine Finset.sum_congr rfl fun j _ => by by_cases hj : j ∈ W1 <;> simp [hi, hj]
            · rw [if_neg hi]; simp [hi]
    have he2 : edges W2 = ∑ i ∈ U, ∑ j ∈ U, (if i ∈ W2 ∧ j ∈ W2 then w i j else 0) := by
      calc edges W2 = ∑ i ∈ U, if i ∈ W2 then ∑ j ∈ U, if j ∈ W2 then w i j else 0 else 0 := by
            simp_rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]
            have hi2 : U ∩ W2 = W2 := Finset.inter_eq_right.2 (Finset.subset_union_right)
            rw [hi2]
        _ = ∑ i ∈ U, ∑ j ∈ U, (if i ∈ W2 ∧ j ∈ W2 then w i j else 0) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hi : i ∈ W2
            · rw [if_pos hi]
              refine Finset.sum_congr rfl fun j _ => by by_cases hj : j ∈ W2 <;> simp [hi, hj]
            · rw [if_neg hi]; simp [hi]
    rw [he1, he2]
    dsimp [cost, edges]
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hpoint i hi j hj
  obtain ⟨fU, hfU⟩ : ∃ fU : V → Bool, 2 * cost U fU + edges W1 + edges W2 ≤ edges U := by
    by_cases hle : cost U f1 ≤ cost U f2
    · exact ⟨f1, by omega⟩
    · exact ⟨f2, by omega⟩
  have more (T : Finset V) : ∃ f : V → Bool, 2 * cost (U ∪ T) f + edges U ≤ edges (U ∪ T) + 2 * cost U fU := by
    induction T using Finset.induction_on with
    | empty => exact ⟨fU, by simp [add_comm]⟩
    | @insert x T _ ih =>
      obtain ⟨f, bound⟩ := ih
      by_cases old : x ∈ U ∪ T
      · have eq : U ∪ insert x T = U ∪ T := by rw [Finset.union_insert, Finset.insert_eq_of_mem old]
        exact ⟨f, by rwa [eq]⟩
      · let UT := U ∪ insert x T
        have tx : x ∈ UT := Finset.mem_union_right _ (Finset.mem_insert_self _ _)
        have er : UT.erase x = U ∪ T := by
          change (U ∪ insert x T).erase x = _
          rw [Finset.union_insert, Finset.erase_insert old]
        obtain ⟨g, extra⟩ := extend_color UT tx w sym diag f
        have inc := erase_total UT tx w sym (diag x)
        rw [er] at extra inc
        change cost UT g ≤ cost (U ∪ T) f + 2 * ((∑ j ∈ U ∪ T, w x j) / 2) at extra
        change edges UT = edges (U ∪ T) + 2 * (∑ j ∈ U ∪ T, w x j) at inc
        refine ⟨g, ?_⟩
        change 2 * cost UT g + edges U ≤ edges UT + 2 * cost U fU
        omega
  obtain ⟨f, hf⟩ := more univ
  have allVerts : U ∪ univ = univ := Finset.eq_univ_of_forall fun x => Finset.mem_union_right _ (Finset.mem_univ x)
  rw [allVerts] at hf
  have hcomb : 2 * cost univ f + edges W1 + edges W2 ≤ edges univ := by omega
  let S := univ.filter (fun x : V => f x = true)
  have hcost_eq : cost univ f = 2 * (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card := by
    have h1' : (∑ x : V, ∑ y : V, if G.Adj x y ∧ f x = f y then 1 else 0) =
        2 * (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card := by
      convert sum_adj_filter_eq_twice_card G (fun x y => f x = f y)
        (fun _ _ h => h.symm) (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))
        (fun x y => by
          rw [same_mk]
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          cases f x <;> cases f y <;> simp)
    have h2' : cost univ f = ∑ x : V, ∑ y : V, if G.Adj x y ∧ f x = f y then 1 else 0 := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      by_cases hx : f x = f y <;> by_cases hadj : G.Adj x y <;> simp [w, hx, hadj]
    exact h2'.trans h1'
  have hedges_sub (W : Finset V) : edges W = 2 * (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ W)).card := by
    have h1' : (∑ x : V, ∑ y : V, if G.Adj x y ∧ x ∈ W ∧ y ∈ W then 1 else 0) =
        2 * (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ W)).card := by
      convert sum_adj_filter_eq_twice_card G (fun x y => x ∈ W ∧ y ∈ W)
        (fun _ _ h => ⟨h.2, h.1⟩) (fun e => ∀ x ∈ e, x ∈ W)
        (fun x y => by
          simp only [Sym2.mem_iff]
          constructor
          · intro h; exact ⟨h x (Or.inl rfl), h y (Or.inr rfl)⟩
          · rintro ⟨hx, hy⟩ z (rfl | rfl) <;> assumption)
    have h2' : edges W = ∑ x : V, ∑ y : V, (if G.Adj x y ∧ x ∈ W ∧ y ∈ W then 1 else 0) := by
      calc edges W = ∑ x : V, if x ∈ W then ∑ y : V, if y ∈ W then w x y else 0 else 0 := by
            simp_rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
            rfl
        _ = ∑ x : V, ∑ y : V, (if G.Adj x y ∧ x ∈ W ∧ y ∈ W then 1 else 0) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            by_cases hx : x ∈ W
            · rw [if_pos hx]
              refine Finset.sum_congr rfl fun y _ => by by_cases hy : y ∈ W <;> simp [w, hx, hy]
            · rw [if_neg hx]; simp [hx]
    exact h2'.trans h1'
  have hedgesUniv : edges univ = 2 * G.edgeFinset.card := by
    have h1' : (∑ x : V, ∑ y : V, if G.Adj x y ∧ True then 1 else 0) =
        2 * (G.edgeFinset.filter (fun _ => True)).card := by
      convert sum_adj_filter_eq_twice_card G (fun _ _ => True)
        (fun _ _ h => h) (fun _ => True) (fun _ _ => Iff.rfl)
    have h2' : edges univ = ∑ x : V, ∑ y : V, if G.Adj x y ∧ True then 1 else 0 := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      by_cases hadj : G.Adj x y <;> simp [w, hadj]
    simpa using h2'.trans h1'
  rw [hcost_eq, hedges_sub W1, hedges_sub W2, hedgesUniv] at hcomb
  exact ⟨S, by omega⟩

lemma maximal_common_neighbor {V : Type} [Fintype V] (G : SimpleGraph V) (hG : G.CliqueFree 3)
    (hmax : ∀ L : SimpleGraph V, G ≤ L → L.CliqueFree 3 → L = G)
    {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    ∃ w : V, G.Adj u w ∧ G.Adj v w := by
  by_contra hno
  push Not at hno
  let L : SimpleGraph V :=
    { Adj := fun x y => G.Adj x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)
      symm := ⟨fun _ _ h => by
        rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl h.symm
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      loopless := ⟨fun x h => by
        rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact G.loopless.irrefl _ h
        · exact hne rfl
        · exact hne rfl⟩ }
  have hGL : G ≤ L := fun _ _ h => Or.inl h
  have hLcf : L.CliqueFree 3 := by
    intro s hs
    rw [isNClique_iff] at hs
    obtain ⟨hpair, hcard⟩ := hs
    rw [Finset.card_eq_three] at hcard
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := hcard
    have hLab : L.Adj a b := hpair (by simp) (by simp) hab
    have hLac : L.Adj a c := hpair (by simp) (by simp) hac
    have hLbc : L.Adj b c := hpair (by simp) (by simp) hbc
    have htri : ∀ x y z : V, L.Adj x y → L.Adj x z → L.Adj y z → False := by
      have edge_case : ∀ x y z : V, L.Adj x y → L.Adj x z → L.Adj y z → ¬ G.Adj x y → False := by
        intro x y z hxy hxz hyz hnot
        have hxy' : (x = u ∧ y = v) ∨ (x = v ∧ y = u) := hxy.resolve_left hnot
        have hx_ne_z : x ≠ z := fun h => by subst h; exact L.loopless.irrefl _ hxz
        have hy_ne_z : y ≠ z := fun h => by subst h; exact L.loopless.irrefl _ hyz
        have hGxz : G.Adj x z := by
          rcases hxz with h | ⟨hx, hz⟩ | ⟨hx, hz⟩
          · exact h
          · exfalso; rcases hxy' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
          · exfalso; rcases hxy' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
        have hGyz : G.Adj y z := by
          rcases hyz with h | ⟨hy, hz⟩ | ⟨hy, hz⟩
          · exact h
          · exfalso; rcases hxy' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
          · exfalso; rcases hxy' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
        rcases hxy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hno z hGxz hGyz
        · exact hno z hGyz hGxz
      intro x y z hxy hxz hyz
      by_cases h1 : G.Adj x y
      · by_cases h2 : G.Adj x z
        · by_cases h3 : G.Adj y z
          · exact tri hG h1 h2 h3
          · exact edge_case y z x hyz hxy.symm hxz.symm h3
        · exact edge_case x z y hxz hxy hyz.symm h2
      · exact edge_case x y z hxy hxz hyz h1
    exact htri a b c hLab hLac hLbc
  have hLG : L = G := hmax L hGL hLcf
  have hadjL : L.Adj u v := Or.inr (Or.inl ⟨rfl, rfl⟩)
  rw [hLG] at hadjL
  exact hnadj hadjL

lemma tr_A4_subset {V : Type} [Fintype V] (G : SimpleGraph V) (hG : G.CliqueFree 3)
    (C : Finset V) (heC : 0 < (G.edgeFinset.filter (fun e => ∀ z ∈ e, z ∈ C)).card) :
    ∃ x ∈ C, ∃ y ∈ C, G.Adj x y ∧
      8 * (G.edgeFinset.filter (fun e => ∀ z ∈ e, z ∈ C)).card ^ 3 ≤
        C.card ^ 4 * (G.edgeFinset.filter (fun e => ∀ z ∈ e,
          z ∈ C.filter (G.Adj x) ∪ C.filter (G.Adj y))).card := by
  classical
  set eC := (G.edgeFinset.filter (fun e => ∀ z ∈ e, z ∈ C)).card
  let N_C (u : V) : Finset V := C.filter (G.Adj u)
  let d_C (u : V) : ℕ := (N_C u).card
  let b_C (x y : V) : ℕ := (G.edgeFinset.filter (fun e => ∀ z ∈ e, z ∈ N_C x ∪ N_C y)).card
  have hwalk : ∀ x ∈ C, ∀ y ∈ C, G.Adj x y →
      b_C x y = ∑ a ∈ C, ∑ b ∈ C, if G.Adj x a ∧ G.Adj a b ∧ G.Adj b y then 1 else 0 := by
    intro x hx y hy hxy
    have hcard_eq : (∑ a ∈ C, ∑ b ∈ C, if G.Adj x a ∧ G.Adj a b ∧ G.Adj b y then 1 else 0) =
        ((C ×ˢ C).filter (fun p => G.Adj x p.1 ∧ G.Adj p.1 p.2 ∧ G.Adj p.2 y)).card := by
      rw [Finset.card_filter, Finset.sum_product]
    rw [hcard_eq]
    symm
    refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product] at hp
      obtain ⟨⟨hp1, hp2⟩, hxa, hab, hby⟩ := hp
      rw [Finset.mem_filter, mem_edgeFinset]
      refine ⟨hab, fun z hz => ?_⟩
      rcases Sym2.mem_iff.1 hz with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hp1, hxa⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hp2, hby.symm⟩)
    · intro p1 hp1 p2 hp2 heq
      rw [Finset.mem_filter, Finset.mem_product] at hp1 hp2
      rcases Sym2.eq_iff.1 heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · exfalso
        have hxa1 : G.Adj x p1.1 := hp1.2.1
        have hpb2 : G.Adj p2.2 y := hp2.2.2.2
        rw [← h1] at hpb2
        exact tri hG hxa1 hxy hpb2
    · intro e he
      rw [Finset.mem_filter, mem_edgeFinset] at he
      induction e using Sym2.ind with
      | h a b =>
        have ha : a ∈ N_C x ∪ N_C y := he.2 a (Sym2.mem_iff.2 (Or.inl rfl))
        have hb : b ∈ N_C x ∪ N_C y := he.2 b (Sym2.mem_iff.2 (Or.inr rfl))
        have hax : ¬ (a ∈ N_C x ∧ b ∈ N_C x) := fun ⟨h1, h2⟩ =>
          tri hG (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2 he.1
        have hay : ¬ (a ∈ N_C y ∧ b ∈ N_C y) := fun ⟨h1, h2⟩ =>
          tri hG (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2 he.1
        rcases Finset.mem_union.1 ha with hax' | hay' <;> rcases Finset.mem_union.1 hb with hbx' | hby'
        · exact (hax ⟨hax', hbx'⟩).elim
        · refine ⟨(a, b), Finset.mem_filter.2 ⟨Finset.mem_product.2
            ⟨(Finset.mem_filter.1 hax').1, (Finset.mem_filter.1 hby').1⟩,
            (Finset.mem_filter.1 hax').2, he.1, (Finset.mem_filter.1 hby').2.symm⟩, rfl⟩
        · refine ⟨(b, a), Finset.mem_filter.2 ⟨Finset.mem_product.2
            ⟨(Finset.mem_filter.1 hbx').1, (Finset.mem_filter.1 hay').1⟩,
            (Finset.mem_filter.1 hbx').2, he.1.symm, (Finset.mem_filter.1 hay').2.symm⟩, Sym2.eq_swap⟩
        · exact (hay ⟨hay', hby'⟩).elim
  let E_C : Finset (V × V) := (C ×ˢ C).filter (fun p => G.Adj p.1 p.2)
  have hEC_card : E_C.card = 2 * eC := by
    have h1 : E_C.card = ∑ x : V, ∑ y : V, if G.Adj x y ∧ x ∈ C ∧ y ∈ C then 1 else 0 := by
      simp only [E_C, Finset.card_filter, Finset.sum_product]
      calc ∑ x ∈ C, ∑ y ∈ C, (if G.Adj x y then 1 else 0)
          = ∑ x : V, if x ∈ C then ∑ y : V, if y ∈ C then (if G.Adj x y then 1 else 0) else 0 else 0 := by
              simp_rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        _ = ∑ x : V, ∑ y : V, if G.Adj x y ∧ x ∈ C ∧ y ∈ C then 1 else 0 := by
              refine Finset.sum_congr rfl fun x _ => ?_
              by_cases hx : x ∈ C
              · rw [if_pos hx]
                refine Finset.sum_congr rfl fun y _ => by by_cases hy : y ∈ C <;> simp [hx, hy]
              · rw [if_neg hx]; simp [hx]
    have h2 : (∑ x : V, ∑ y : V, if G.Adj x y ∧ x ∈ C ∧ y ∈ C then 1 else 0) = 2 * eC := by
      convert sum_adj_filter_eq_twice_card G (fun x y => x ∈ C ∧ y ∈ C)
        (fun _ _ h => ⟨h.2, h.1⟩) (fun e => ∀ z ∈ e, z ∈ C)
        (fun x y => by
          simp only [Sym2.mem_iff]
          constructor
          · intro h; exact ⟨h x (Or.inl rfl), h y (Or.inr rfl)⟩
          · rintro ⟨hx, hy⟩ z (rfl | rfl) <;> assumption)
    exact h1.trans h2
  have hsum_deg : ∑ w ∈ C, d_C w = 2 * eC := by
    rw [← hEC_card]
    simp only [E_C, Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [d_C, N_C, Finset.card_filter]
  have hsum_b : ∑ p ∈ E_C, b_C p.1 p.2 =
      ∑ x ∈ C, ∑ b ∈ C, (N_C x ∩ N_C b).card ^ 2 := by
    calc ∑ p ∈ E_C, b_C p.1 p.2
        = ∑ x ∈ C, ∑ y ∈ C, if G.Adj x y then b_C x y else 0 := by
          rw [Finset.sum_filter, Finset.sum_product]
      _ = ∑ x ∈ C, ∑ y ∈ C, ∑ a ∈ C, ∑ b ∈ C,
            if G.Adj x y ∧ G.Adj x a ∧ G.Adj a b ∧ G.Adj b y then (1 : ℕ) else 0 := by
          refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
          by_cases hxy : G.Adj x y
          · rw [if_pos hxy, hwalk x hx y hy hxy]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by simp [hxy]
          · simp [hxy]
      _ = ∑ x ∈ C, ∑ b ∈ C, (∑ a ∈ C, if G.Adj x a ∧ G.Adj b a then (1 : ℕ) else 0) *
            (∑ y ∈ C, if G.Adj x y ∧ G.Adj b y then (1 : ℕ) else 0) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          calc (∑ y ∈ C, ∑ a ∈ C, ∑ b ∈ C, (if G.Adj x y ∧ G.Adj x a ∧ G.Adj a b ∧ G.Adj b y then (1 : ℕ) else 0))
              = ∑ a ∈ C, ∑ y ∈ C, ∑ b ∈ C, (if G.Adj x y ∧ G.Adj x a ∧ G.Adj a b ∧ G.Adj b y then (1 : ℕ) else 0) :=
                Finset.sum_comm
            _ = ∑ a ∈ C, ∑ b ∈ C, ∑ y ∈ C, (if G.Adj x y ∧ G.Adj x a ∧ G.Adj a b ∧ G.Adj b y then (1 : ℕ) else 0) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ b ∈ C, ∑ a ∈ C, ∑ y ∈ C, (if G.Adj x y ∧ G.Adj x a ∧ G.Adj a b ∧ G.Adj b y then (1 : ℕ) else 0) :=
                Finset.sum_comm
            _ = ∑ b ∈ C, (∑ a ∈ C, if G.Adj x a ∧ G.Adj b a then (1 : ℕ) else 0) *
                  (∑ y ∈ C, if G.Adj x y ∧ G.Adj b y then (1 : ℕ) else 0) := by
                refine Finset.sum_congr rfl fun b _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun y _ => ?_
                by_cases hxa : G.Adj x a <;> by_cases hba : G.Adj b a <;>
                  by_cases hxy : G.Adj x y <;> by_cases hby : G.Adj b y <;>
                  simp [hxa, hba, hxy, hby, adj_comm]
      _ = ∑ x ∈ C, ∑ b ∈ C, (N_C x ∩ N_C b).card ^ 2 := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun b _ => ?_
          have hcard : (N_C x ∩ N_C b).card = ∑ a ∈ C, if G.Adj x a ∧ G.Adj b a then 1 else 0 := by
            have heq : N_C x ∩ N_C b = C.filter (fun a => G.Adj x a ∧ G.Adj b a) := by
              ext a; simp only [N_C, Finset.mem_inter, Finset.mem_filter]; tauto
            rw [heq, Finset.card_filter]
          rw [← hcard, sq]
  have hsum_codeg : ∑ x ∈ C, ∑ b ∈ C, (N_C x ∩ N_C b).card = ∑ w ∈ C, d_C w ^ 2 := by
    calc ∑ x ∈ C, ∑ b ∈ C, (N_C x ∩ N_C b).card
        = ∑ x ∈ C, ∑ b ∈ C, ∑ w ∈ C, if G.Adj w x ∧ G.Adj w b then (1 : ℕ) else 0 := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun b _ => ?_
          have heq : N_C x ∩ N_C b = C.filter (fun w => G.Adj w x ∧ G.Adj w b) := by
            ext w; simp only [N_C, Finset.mem_inter, Finset.mem_filter, adj_comm]; tauto
          rw [heq, Finset.card_filter]
      _ = ∑ x ∈ C, ∑ w ∈ C, ∑ b ∈ C, if G.Adj w x ∧ G.Adj w b then (1 : ℕ) else 0 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ w ∈ C, ∑ x ∈ C, ∑ b ∈ C, if G.Adj w x ∧ G.Adj w b then (1 : ℕ) else 0 :=
          Finset.sum_comm
      _ = ∑ w ∈ C, d_C w ^ 2 := by
          refine Finset.sum_congr rfl fun w _ => ?_
          dsimp only [d_C, N_C]
          rw [sq, Finset.card_filter, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by by_cases hx : G.Adj w x <;> by_cases hb : G.Adj w b <;> simp [hx, hb]
  have hcs1 : (2 * eC) ^ 2 ≤ C.card * ∑ w ∈ C, d_C w ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := C) (f := d_C)
    rwa [hsum_deg] at this
  have hcs2 : (∑ w ∈ C, d_C w ^ 2) ^ 2 ≤ C.card ^ 2 * ∑ p ∈ E_C, b_C p.1 p.2 := by
    have := sq_sum_le_card_mul_sum_sq (s := C ×ˢ C) (f := fun p => (N_C p.1 ∩ N_C p.2).card)
    rw [Finset.card_product, ← sq, Finset.sum_product, hsum_codeg] at this
    rw [hsum_b, ← Finset.sum_product']
    exact this
  have hEC_ne : E_C.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨p, hp_mem, hp_max⟩ := Finset.exists_max_image E_C (fun p => b_C p.1 p.2) hEC_ne
  have hmax_sum : ∑ q ∈ E_C, b_C q.1 q.2 ≤ (2 * eC) * b_C p.1 p.2 := by
    calc ∑ q ∈ E_C, b_C q.1 q.2 ≤ ∑ _q ∈ E_C, b_C p.1 p.2 :=
          Finset.sum_le_sum fun q hq => hp_max q hq
      _ = (2 * eC) * b_C p.1 p.2 := by rw [Finset.sum_const, hEC_card, smul_eq_mul]
  have h16 : 16 * eC ^ 4 ≤ C.card ^ 4 * ((2 * eC) * b_C p.1 p.2) := by
    calc 16 * eC ^ 4 = ((2 * eC) ^ 2) ^ 2 := by ring
      _ ≤ (C.card * ∑ w ∈ C, d_C w ^ 2) ^ 2 := Nat.pow_le_pow_left hcs1 2
      _ = C.card ^ 2 * (∑ w ∈ C, d_C w ^ 2) ^ 2 := by ring
      _ ≤ C.card ^ 2 * (C.card ^ 2 * ∑ q ∈ E_C, b_C q.1 q.2) :=
          Nat.mul_le_mul_left _ hcs2
      _ = C.card ^ 4 * ∑ q ∈ E_C, b_C q.1 q.2 := by ring
      _ ≤ C.card ^ 4 * ((2 * eC) * b_C p.1 p.2) := Nat.mul_le_mul_left _ hmax_sum
  have h8 : 8 * eC ^ 3 ≤ C.card ^ 4 * b_C p.1 p.2 := by
    have hmul : (2 * eC) * (8 * eC ^ 3) ≤ (2 * eC) * (C.card ^ 4 * b_C p.1 p.2) := by nlinarith
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  rw [Finset.mem_filter, Finset.mem_product] at hp_mem
  exact ⟨p.1, hp_mem.1.1, p.2, hp_mem.1.2, hp_mem.2, h8⟩

lemma edge_selection_weighted {n : ℕ} {V : Type} [Fintype V] (hcard : Fintype.card V = 5 * n)
    (G : SimpleGraph V) (hEpos : 0 < G.edgeFinset.card) :
    ∃ u v : V, G.Adj u v ∧
      3424 * G.edgeFinset.card ^ 2 + 1000 * n ^ 2 * G.edgeFinset.card ≤
        428 * (5 * n) ^ 2 * ((∑ a ∈ G.neighborFinset u, G.degree a) +
          ∑ b ∈ G.neighborFinset v, G.degree b) +
          10 * (5 * n) ^ 3 * (G.degree u + G.degree v) := by
  classical
  set N := Fintype.card V
  set E := G.edgeFinset.card
  let P (u : V) := ∑ a ∈ G.neighborFinset u, G.degree a
  let w_edge (p : V × V) :=
    428 * N ^ 2 * (P p.1 + P p.2) + 10 * N ^ 3 * (G.degree p.1 + G.degree p.2)
  let E_ord : Finset (V × V) := (univ : Finset (V × V)).filter (fun p => G.Adj p.1 p.2)
  have hE_card : E_ord.card = 2 * E := by
    have h1 : E_ord.card = ∑ x : V, ∑ y : V, if G.Adj x y ∧ True then 1 else 0 := by
      simp only [E_ord, Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      by_cases h : G.Adj x y <;> simp [h]
    have h2 : (∑ x : V, ∑ y : V, if G.Adj x y ∧ True then 1 else 0) =
        2 * (G.edgeFinset.filter (fun _ => True)).card := by
      convert sum_adj_filter_eq_twice_card G (fun _ _ => True) (fun _ _ h => h) (fun _ => True)
        (fun _ _ => Iff.rfl)
    simpa [E] using h1.trans h2
  have hE_ne : E_ord.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨p, hp_mem, hp_max⟩ := Finset.exists_max_image E_ord w_edge hE_ne
  have hsum_P : ∑ q ∈ E_ord, (P q.1 + P q.2) =
      2 * ∑ u : V, ∑ a ∈ G.neighborFinset u, G.degree u * G.degree a := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    have h1 : ∑ x : V, ∑ y : V, (if G.Adj x y then P x + P y else 0) =
        (∑ x : V, ∑ y : V, if G.Adj x y then P x else 0) +
        (∑ x : V, ∑ y : V, if G.Adj x y then P y else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => by by_cases h : G.Adj x y <;> simp [h]
    have hL : ∑ x : V, ∑ y : V, (if G.Adj x y then P x else 0) =
        ∑ u : V, ∑ a ∈ G.neighborFinset u, G.degree u * G.degree a := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, ← G.neighborFinset_eq_filter,
        G.card_neighborFinset_eq_degree, Finset.mul_sum]
    have hR : ∑ x : V, ∑ y : V, (if G.Adj x y then P y else 0) =
        ∑ u : V, ∑ a ∈ G.neighborFinset u, G.degree u * G.degree a := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      have heq : ∑ x : V, (if G.Adj x y then P y else 0) =
          ∑ x : V, (if G.Adj y x then P y else 0) :=
        Finset.sum_congr rfl fun x _ => by simp only [G.adj_comm x y]
      rw [heq, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, ← G.neighborFinset_eq_filter,
        G.card_neighborFinset_eq_degree, Finset.mul_sum]
    rw [h1, hL, hR]
    omega
  have hsum_d : ∑ q ∈ E_ord, (G.degree q.1 + G.degree q.2) = 2 * ∑ u : V, G.degree u ^ 2 := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    have h1 : ∑ x : V, ∑ y : V, (if G.Adj x y then G.degree x + G.degree y else 0) =
        (∑ x : V, ∑ y : V, if G.Adj x y then G.degree x else 0) +
        (∑ x : V, ∑ y : V, if G.Adj x y then G.degree y else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => by by_cases h : G.Adj x y <;> simp [h]
    have hL : ∑ x : V, ∑ y : V, (if G.Adj x y then G.degree x else 0) = ∑ u : V, G.degree u ^ 2 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, ← G.neighborFinset_eq_filter,
        G.card_neighborFinset_eq_degree, sq]
    have hR : ∑ x : V, ∑ y : V, (if G.Adj x y then G.degree y else 0) = ∑ u : V, G.degree u ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      have heq : ∑ x : V, (if G.Adj x y then G.degree y else 0) =
          ∑ x : V, (if G.Adj y x then G.degree y else 0) :=
        Finset.sum_congr rfl fun x _ => by simp only [G.adj_comm x y]
      rw [heq, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, ← G.neighborFinset_eq_filter,
        G.card_neighborFinset_eq_degree, sq]
    rw [h1, hL, hR]
    omega
  have hsum_w : ∑ q ∈ E_ord, w_edge q =
      428 * N ^ 2 * (∑ q ∈ E_ord, (P q.1 + P q.2)) +
        10 * N ^ 3 * (∑ q ∈ E_ord, (G.degree q.1 + G.degree q.2)) := by
    simp only [w_edge, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hbr := blakley_roy_three G
  have hcs : (2 * E) ^ 2 ≤ N * ∑ u : V, G.degree u ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset V)) (f := fun u => G.degree u)
    rwa [Finset.card_univ, G.sum_degrees_eq_twice_card_edges] at this
  have hbound : 2 * (3424 * E ^ 3 + 1000 * n ^ 2 * E ^ 2) ≤ (2 * E) * w_edge p := by
    have hle : ∑ q ∈ E_ord, w_edge q ≤ (2 * E) * w_edge p := by
      calc ∑ q ∈ E_ord, w_edge q ≤ ∑ _q ∈ E_ord, w_edge p := Finset.sum_le_sum fun q hq => hp_max q hq
        _ = (2 * E) * w_edge p := by rw [Finset.sum_const, hE_card, smul_eq_mul]
    rw [hsum_w, hsum_P, hsum_d] at hle
    have h1 : 8 * E ^ 3 ≤ N ^ 2 * ∑ u : V, ∑ a ∈ G.neighborFinset u, G.degree u * G.degree a := by
      calc 8 * E ^ 3 = (2 * E) ^ 3 := by ring
        _ ≤ N ^ 2 * ∑ u : V, ∑ a ∈ G.neighborFinset u, G.degree u * G.degree a := by
          simpa [E, N] using hbr
    have h2 : 4 * E ^ 2 ≤ N * ∑ u : V, G.degree u ^ 2 := by
      calc 4 * E ^ 2 = (2 * E) ^ 2 := by ring
        _ ≤ N * ∑ u : V, G.degree u ^ 2 := hcs
    have hterm1 : 6848 * E ^ 3 ≤ 428 * N ^ 2 * (2 * ∑ u : V, ∑ a ∈ G.neighborFinset u, G.degree u * G.degree a) := by
      calc 6848 * E ^ 3 = 856 * (8 * E ^ 3) := by ring
        _ ≤ 856 * (N ^ 2 * ∑ u : V, ∑ a ∈ G.neighborFinset u, G.degree u * G.degree a) :=
            Nat.mul_le_mul_left _ h1
        _ = 428 * N ^ 2 * (2 * ∑ u : V, ∑ a ∈ G.neighborFinset u, G.degree u * G.degree a) := by ring
    have hterm2 : 2000 * n ^ 2 * E ^ 2 ≤ 10 * N ^ 3 * (2 * ∑ u : V, G.degree u ^ 2) := by
      calc 2000 * n ^ 2 * E ^ 2 = 20 * (25 * n ^ 2) * (4 * E ^ 2) := by ring
        _ = 20 * N ^ 2 * (4 * E ^ 2) := by rw [hcard]; ring
        _ ≤ 20 * N ^ 2 * (N * ∑ u : V, G.degree u ^ 2) := Nat.mul_le_mul_left _ h2
        _ = 10 * N ^ 3 * (2 * ∑ u : V, G.degree u ^ 2) := by ring
    calc 2 * (3424 * E ^ 3 + 1000 * n ^ 2 * E ^ 2)
        = 6848 * E ^ 3 + 2000 * n ^ 2 * E ^ 2 := by ring
      _ ≤ 428 * N ^ 2 * (2 * ∑ u : V, ∑ a ∈ G.neighborFinset u, G.degree u * G.degree a) +
          10 * N ^ 3 * (2 * ∑ u : V, G.degree u ^ 2) := Nat.add_le_add hterm1 hterm2
      _ ≤ (2 * E) * w_edge p := hle
  have hdiv : 3424 * E ^ 2 + 1000 * n ^ 2 * E ≤ w_edge p := by
    have hmul : (2 * E) * (3424 * E ^ 2 + 1000 * n ^ 2 * E) ≤ (2 * E) * w_edge p := by
      linarith [hbound]
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  refine ⟨p.1, p.2, (Finset.mem_filter.1 hp_mem).2, ?_⟩
  simpa [w_edge, N, hcard] using hdiv

lemma amgm5_int (X Y : ℤ) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    3125 * X * Y ^ 4 ≤ (X + 4 * Y) ^ 5 := by
  have hid : (X + 4 * Y) ^ 5 - 3125 * X * Y ^ 4 =
      (X - Y) ^ 2 * (X ^ 3 + 22 * X ^ 2 * Y + 203 * X * Y ^ 2 + 1024 * Y ^ 3) := by ring
  have hnonneg : 0 ≤ (X - Y) ^ 2 * (X ^ 3 + 22 * X ^ 2 * Y + 203 * X * Y ^ 2 + 1024 * Y ^ 3) := by
    positivity
  linarith

lemma bernstein5_int (t K : ℤ) (h1 : 3 * K ≤ 100 * t) (h2 : 100 * t ≤ 4 * K) :
    32 * (3600 * t + 83 * K) ^ 5 ≤ 305175781250 * (100 * t) ^ 3 * K ^ 2 := by
  set w' : ℤ := 4 * K - 100 * t
  set s : ℤ := 100 * t - 3 * K
  have hw' : 0 ≤ w' := by omega
  have hs : 0 ≤ s := by omega
  have hK : K = w' + s := by dsimp [w', s]; ring
  have ht : 100 * t = 3 * w' + 4 * s := by dsimp [w', s]; ring
  have hlin : 3600 * t + 83 * K = 191 * w' + 227 * s := by dsimp [w', s]; ring
  have hdiff : 305175781250 * (3 * w' + 4 * s) ^ 3 * (w' + s) ^ 2 -
      32 * (191 * w' + 227 * s) ^ 5 =
      105509231318 * w' ^ 5 + 1101519290980 * w' ^ 4 * s +
      3207851420870 * w' ^ 3 * s ^ 2 + 3830048199640 * w' ^ 2 * s ^ 3 +
      1863744079040 * w' * s ^ 4 + 243602322976 * s ^ 5 := by ring
  have hpos : 0 ≤ 105509231318 * w' ^ 5 + 1101519290980 * w' ^ 4 * s +
      3207851420870 * w' ^ 3 * s ^ 2 + 3830048199640 * w' ^ 2 * s ^ 3 +
      1863744079040 * w' * s ^ 4 + 243602322976 * s ^ 5 := by positivity
  rw [hlin, ht, hK]
  linarith

lemma linearize_5_nat (t n q C : ℕ) (h1 : 3 * (5 * n) ^ 2 ≤ 100 * t)
    (h2 : 100 * t ≤ 4 * (5 * n) ^ 2) (h8t : 8 * t ^ 3 ≤ C ^ 4 * q) :
    3600 * t + 83 * (5 * n) ^ 2 ≤ 25000 * q + 250 * C * (5 * n) := by
  have hamgmZ := amgm5_int (400 * (q : ℤ)) ((C : ℤ) * (5 * n)) (by positivity) (by positivity)
  have h8tZ : 8 * (t : ℤ) ^ 3 ≤ (C : ℤ) ^ 4 * q := by exact_mod_cast h8t
  have hstep1 : 10000000 * (t : ℤ) ^ 3 * (5 * n : ℤ) ^ 4 ≤
      (400 * (q : ℤ) + 4 * ((C : ℤ) * (5 * n))) ^ 5 := by
    have hmul : 1250000 * (5 * (n : ℤ)) ^ 4 * (8 * (t : ℤ) ^ 3) ≤
        1250000 * (5 * (n : ℤ)) ^ 4 * ((C : ℤ) ^ 4 * q) :=
      mul_le_mul_of_nonneg_left h8tZ (by positivity)
    calc 10000000 * (t : ℤ) ^ 3 * (5 * n : ℤ) ^ 4
        = 1250000 * (5 * (n : ℤ)) ^ 4 * (8 * (t : ℤ) ^ 3) := by ring
      _ ≤ 1250000 * (5 * (n : ℤ)) ^ 4 * ((C : ℤ) ^ 4 * q) := hmul
      _ = 3125 * (400 * (q : ℤ)) * ((C : ℤ) * (5 * n)) ^ 4 := by ring
      _ ≤ (400 * (q : ℤ) + 4 * ((C : ℤ) * (5 * n))) ^ 5 := hamgmZ
  have hbern := bernstein5_int (t : ℤ) ((5 * (n : ℤ)) ^ 2)
    (by exact_mod_cast h1) (by exact_mod_cast h2)
  have hpow5Z : (2 * (3600 * (t : ℤ) + 83 * (5 * n) ^ 2)) ^ 5 ≤
      (125 * (400 * (q : ℤ) + 4 * ((C : ℤ) * (5 * n)))) ^ 5 := by
    calc (2 * (3600 * (t : ℤ) + 83 * (5 * n) ^ 2)) ^ 5
        = 32 * (3600 * (t : ℤ) + 83 * (5 * n) ^ 2) ^ 5 := by ring
      _ ≤ 305175781250 * (100 * (t : ℤ)) ^ 3 * ((5 * (n : ℤ)) ^ 2) ^ 2 := hbern
      _ = 30517578125 * (10000000 * (t : ℤ) ^ 3 * (5 * n : ℤ) ^ 4) := by ring
      _ ≤ 30517578125 * (400 * (q : ℤ) + 4 * ((C : ℤ) * (5 * n))) ^ 5 :=
          mul_le_mul_of_nonneg_left hstep1 (by norm_num)
      _ = (125 * (400 * (q : ℤ) + 4 * ((C : ℤ) * (5 * n)))) ^ 5 := by ring
  have h5Z : 2 * (3600 * (t : ℤ) + 83 * (5 * n) ^ 2) ≤
      125 * (400 * (q : ℤ) + 4 * ((C : ℤ) * (5 * n))) :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 5 ≠ 0)).1 hpow5Z
  have hlinZ : 3600 * (t : ℤ) + 83 * (5 * n) ^ 2 ≤ 25000 * (q : ℤ) + 250 * C * (5 * n) := by
    linarith only [h5Z]
  exact_mod_cast hlinZ

lemma combine_quad_int (n E P D C b q t : ℤ)
    (ht : t = n ^ 2 - b) (hC : C = 5 * n - D) (hbq : b + q ≤ E - 2 * n ^ 2)
    (hP : n ^ 2 + P ≤ E + 2 * b)
    (hw : 3424 * E ^ 2 + 1000 * n ^ 2 * E ≤ 428 * (5 * n) ^ 2 * P + 10 * (5 * n) ^ 3 * D)
    (hlin : 3600 * t + 83 * (5 * n) ^ 2 ≤ 25000 * q + 250 * C * (5 * n)) :
    3424 * E ^ 2 - 34700 * n ^ 2 * E + 60125 * n ^ 4 ≤ 0 := by
  rw [ht, hC] at hlin
  have hcomb1 : 428 * P + 10 * (5 * n) * D ≤ 1428 * E - 2405 * n ^ 2 := by linarith
  have hmul : 25 * n ^ 2 * (428 * P + 10 * (5 * n) * D) ≤
      25 * n ^ 2 * (1428 * E - 2405 * n ^ 2) :=
    mul_le_mul_of_nonneg_left hcomb1 (by positivity)
  linarith

lemma quad_contra_int (n E : ℤ) (hn : 1 ≤ n)
    (hle : 3424 * E ^ 2 - 34700 * n ^ 2 * E + 60125 * n ^ 4 ≤ 0)
    (hu : 200 * E ≤ 443 * n ^ 2) : False := by
  set u : ℤ := 443 * n ^ 2 - 200 * E
  have hu0 : 0 ≤ u := by omega
  have hid : 40000 * (3424 * E ^ 2 - 34700 * n ^ 2 * E + 60125 * n ^ 4) =
      2536576 * n ^ 4 + 3906336 * n ^ 2 * u + 3424 * u ^ 2 := by
    dsimp [u]; ring
  have hn4 : (1 : ℤ) ≤ n ^ 4 := one_le_pow₀ hn
  have hnu : 0 ≤ n ^ 2 * u := by positivity
  have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
  linarith

lemma lower_density_2215 {n : ℕ} {V : Type} [Fintype V] (hcard : Fintype.card V = 5 * n)
    (hn : 0 < n) (G : SimpleGraph V) (hG : G.CliqueFree 3) (hEpos : 0 < G.edgeFinset.card)
    (hno_cut : ∀ S : Finset V,
      n ^ 2 < (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card)
    (hbip : ∀ W : Finset V, ∀ b : V → Bool, (∀ x ∈ W, ∀ y ∈ W, G.Adj x y → b x ≠ b y) →
      2 * n ^ 2 + 1 + (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ W)).card < G.edgeFinset.card)
    (hdisj : ∀ W1 W2 : Finset V, Disjoint W1 W2 → ∀ b1 b2 : V → Bool,
      (∀ x ∈ W1, ∀ y ∈ W1, G.Adj x y → b1 x ≠ b1 y) →
      (∀ x ∈ W2, ∀ y ∈ W2, G.Adj x y → b2 x ≠ b2 y) →
      2 * n ^ 2 + 1 + (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ W1)).card +
        (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ W2)).card < G.edgeFinset.card) :
    443 * n ^ 2 < 200 * G.edgeFinset.card := by
  classical
  by_contra hcon
  rw [not_lt] at hcon
  set E := G.edgeFinset.card
  set N := Fintype.card V
  obtain ⟨u, v, huv, hw⟩ := edge_selection_weighted hcard G hEpos
  let W1 := G.neighborFinset u ∪ G.neighborFinset v
  let C := (univ : Finset V) \ W1
  set b := (G.edgeFinset.filter (fun e => ∀ z ∈ e, z ∈ W1)).card
  set eC := (G.edgeFinset.filter (fun e => ∀ z ∈ e, z ∈ C)).card
  have hdisj_uv : Disjoint (G.neighborFinset u) (G.neighborFinset v) := by
    rw [Finset.disjoint_left]
    intro z hzu hzv
    exact tri hG huv ((mem_neighborFinset _ _ _).1 hzu) ((mem_neighborFinset _ _ _).1 hzv)
  have hW1_card : W1.card = G.degree u + G.degree v := by
    rw [Finset.card_union_of_disjoint hdisj_uv, G.card_neighborFinset_eq_degree,
      G.card_neighborFinset_eq_degree]
  have hC_card : C.card + G.degree u + G.degree v = 5 * n := by
    have h1 := Finset.card_sdiff_add_card_inter (univ : Finset V) W1
    have h2 : (univ : Finset V) ∩ W1 = W1 := Finset.univ_inter W1
    change C.card + (univ ∩ W1).card = N at h1
    rw [h2, hW1_card, hcard] at h1
    omega
  have hsame_split : (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ W1 ↔ y ∈ W1))).card =
      b + eC := by
    have heq : G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ W1 ↔ y ∈ W1)) =
        (G.edgeFinset.filter (fun e => ∀ z ∈ e, z ∈ W1)) ∪
        (G.edgeFinset.filter (fun e => ∀ z ∈ e, z ∈ C)) := by
      ext e
      induction e using Sym2.ind with
      | h x y =>
        simp only [Finset.mem_filter, Finset.mem_union, Sym2.mem_iff,
          forall_eq_or_imp, forall_eq, C, Finset.mem_sdiff, Finset.mem_univ, true_and]
        tauto
    have hdj : Disjoint (G.edgeFinset.filter (fun e => ∀ z ∈ e, z ∈ W1))
        (G.edgeFinset.filter (fun e => ∀ z ∈ e, z ∈ C)) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      induction e using Sym2.ind with
      | h x y =>
        have hx1 := (Finset.mem_filter.1 he1).2 x (Sym2.mem_iff.2 (Or.inl rfl))
        have hx2 := (Finset.mem_filter.1 he2).2 x (Sym2.mem_iff.2 (Or.inl rfl))
        exact (Finset.mem_sdiff.1 hx2).2 hx1
    rw [heq, Finset.card_union_of_disjoint hdj]
  have hno_W1 := hno_cut W1
  rw [hsame_split] at hno_W1
  have hb_prop : ∀ x ∈ W1, ∀ y ∈ W1, G.Adj x y →
      decide (x ∈ G.neighborFinset u) ≠ decide (y ∈ G.neighborFinset u) := by
    intro x hx y hy hxy
    by_cases hxu : x ∈ G.neighborFinset u <;> by_cases hyu : y ∈ G.neighborFinset u
    · exact (tri hG ((mem_neighborFinset _ _ _).1 hxu) ((mem_neighborFinset _ _ _).1 hyu) hxy).elim
    · simp [hxu, hyu]
    · simp [hxu, hyu]
    · have hxv : x ∈ G.neighborFinset v := (Finset.mem_union.1 hx).resolve_left hxu
      have hyv : y ∈ G.neighborFinset v := (Finset.mem_union.1 hy).resolve_left hyu
      exact (tri hG ((mem_neighborFinset _ _ _).1 hxv) ((mem_neighborFinset _ _ _).1 hyv) hxy).elim
  have hb_lt := hbip W1 (fun x => decide (x ∈ G.neighborFinset u)) hb_prop
  have hb_bound : 4 * b ≤ n ^ 2 ∧ b < n ^ 2 := by
    have : n ^ 2 ≥ 1 := Nat.one_le_pow 2 n hn
    omega
  set t := n ^ 2 - b
  have ht_add : t + b = n ^ 2 := Nat.sub_add_cancel hb_bound.2.le
  have ht_pos : 0 < t := by omega
  have ht_le_eC : t ≤ eC := by omega
  have ht_range : 3 * (5 * n) ^ 2 ≤ 100 * t ∧ 100 * t ≤ 4 * (5 * n) ^ 2 := by
    constructor <;> nlinarith [hb_bound.1]
  obtain ⟨x, hxC, y, hyC, hxy, htr⟩ := tr_A4_subset G hG C (by omega)
  let W2 := C.filter (G.Adj x) ∪ C.filter (G.Adj y)
  set q := (G.edgeFinset.filter (fun e => ∀ z ∈ e, z ∈ W2)).card
  have hW2_disj : Disjoint W1 W2 := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    have hzC : z ∈ C := by
      rcases Finset.mem_union.1 hz2 with h | h
      · exact (Finset.mem_filter.1 h).1
      · exact (Finset.mem_filter.1 h).1
    exact (Finset.mem_sdiff.1 hzC).2 hz1
  have hb2_prop : ∀ a ∈ W2, ∀ c ∈ W2, G.Adj a c →
      decide (G.Adj x a) ≠ decide (G.Adj x c) := by
    intro a ha c hc hac
    by_cases hxa : G.Adj x a <;> by_cases hxc : G.Adj x c
    · exact (tri hG hxa hxc hac).elim
    · simp [hxa, hxc]
    · simp [hxa, hxc]
    · have hya : G.Adj y a := (Finset.mem_filter.1 ((Finset.mem_union.1 ha).resolve_left
        (fun h => hxa (Finset.mem_filter.1 h).2))).2
      have hyc : G.Adj y c := (Finset.mem_filter.1 ((Finset.mem_union.1 hc).resolve_left
        (fun h => hxc (Finset.mem_filter.1 h).2))).2
      exact (tri hG hya hyc hac).elim
  have hbq := hdisj W1 W2 hW2_disj (fun z => decide (z ∈ G.neighborFinset u))
    (fun z => decide (G.Adj x z)) hb_prop hb2_prop
  have h8t : 8 * t ^ 3 ≤ C.card ^ 4 * q := by
    have hpow : t ^ 3 ≤ eC ^ 3 := Nat.pow_le_pow_left ht_le_eC 3
    have htr' : 8 * eC ^ 3 ≤ C.card ^ 4 * q := htr
    omega
  -- 5-term AM-GM + Bernstein polynomial identity in Z to linearize q and C.card
  have hlin := linearize_5_nat t n q C.card ht_range.1 ht_range.2 h8t
  have hunion := union_neighbor_cut_eq G hG huv
  have hno_union := hno_cut (G.neighborFinset u ∪ G.neighborFinset v)
  have hPsum : n ^ 2 + ((∑ a ∈ G.neighborFinset u, G.degree a) +
      (∑ b' ∈ G.neighborFinset v, G.degree b')) ≤ E + 2 * b := by
    have hunion' : (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ W1 ↔ y ∈ W1))).card +
        (∑ a ∈ G.neighborFinset u, G.degree a) +
        (∑ b' ∈ G.neighborFinset v, G.degree b') = E + 2 * b := hunion
    omega
  have hquadZ : 3424 * (E : ℤ) ^ 2 - 34700 * (n : ℤ) ^ 2 * E + 60125 * (n : ℤ) ^ 4 ≤ 0 := by
    have hlinZ : 3600 * (t : ℤ) + 83 * (5 * (n : ℤ)) ^ 2 ≤
        25000 * (q : ℤ) + 250 * (C.card : ℤ) * (5 * n) := by exact_mod_cast hlin
    have htZ : (t : ℤ) = (n : ℤ) ^ 2 - b := by
      have h : (t : ℤ) + b = ((n ^ 2 : ℕ) : ℤ) := by exact_mod_cast ht_add
      push_cast at h; omega
    have hCZ : (C.card : ℤ) = 5 * n - ((G.degree u : ℤ) + G.degree v) := by omega
    have hbqZ : (b : ℤ) + q ≤ E - 2 * (n : ℤ) ^ 2 := by
      have h : (b : ℤ) + q + 2 * ((n ^ 2 : ℕ) : ℤ) ≤ E := by
        have : 2 * n ^ 2 + 1 + b + q < E := hbq
        exact_mod_cast (by omega : b + q + 2 * n ^ 2 ≤ E)
      push_cast at h; omega
    have hPZ : (n : ℤ) ^ 2 + ((∑ a ∈ G.neighborFinset u, G.degree a : ℕ) +
        (∑ b' ∈ G.neighborFinset v, G.degree b' : ℕ) : ℤ) ≤ E + 2 * b := by
      have h : ((n ^ 2 : ℕ) : ℤ) + ((∑ a ∈ G.neighborFinset u, G.degree a : ℕ) +
          (∑ b' ∈ G.neighborFinset v, G.degree b' : ℕ) : ℤ) ≤ E + 2 * b := by
        exact_mod_cast hPsum
      rwa [Nat.cast_pow] at h
    have hwZ : 3424 * (E : ℤ) ^ 2 + 1000 * (n : ℤ) ^ 2 * E ≤
        428 * (5 * (n : ℤ)) ^ 2 * ((∑ a ∈ G.neighborFinset u, G.degree a : ℕ) +
          (∑ b' ∈ G.neighborFinset v, G.degree b' : ℕ) : ℤ) +
          10 * (5 * (n : ℤ)) ^ 3 * ((G.degree u : ℤ) + G.degree v) := by
      exact_mod_cast hw
    exact combine_quad_int n E _ ((G.degree u : ℤ) + G.degree v) C.card b q t
      htZ hCZ hbqZ hPZ hwZ hlinZ
  have hconZ : 200 * (E : ℤ) ≤ 443 * (n : ℤ) ^ 2 := by exact_mod_cast hcon
  exact quad_contra_int n E (by exact_mod_cast hn) hquadZ hconZ

lemma two_le_n_of_c5_not_hom {n : ℕ} {V : Type} [Fintype V] (hcard : Fintype.card V = 5 * n)
    (hn : 0 < n) (G : SimpleGraph V) (hG : G.CliqueFree 3) (v : Fin 5 → V)
    (hv : ∀ i : Fin 5, G.Adj (v i) (v (i + 1)))
    (hmap : ¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x) :
    2 ≤ n := by
  by_contra hlt
  have hn1 : n = 1 := by omega
  have h5 : Fintype.card V = 5 := by omega
  have htri_cyc : ∀ i : Fin 5, v i = v (i + 2) → False := by
    intro i heq
    have h1 : G.Adj (v i) (v (i + 3)) := by
      rw [heq, ← fin5_add2_1 i]
      exact hv (i + 2)
    have h2 : G.Adj (v (i + 3)) (v (i + 4)) := by
      rw [← fin5_add3_1 i]
      exact hv (i + 3)
    have h3 : G.Adj (v (i + 4)) (v i) := by
      have := hv (i + 4)
      rwa [fin5_add4_1 i] at this
    exact tri hG h1 h3.symm h2
  have hinj : Function.Injective v := by
    intro i j hij
    rcases fin5_rel_cases i j with h | h | h | h | h
    · exfalso; rw [← h] at hij; exact G.loopless.irrefl (v i) (by have := hv i; rwa [← hij] at this)
    · exfalso; rw [← h] at hij; exact G.loopless.irrefl (v j) (by have := hv j; rwa [hij] at this)
    · exact h
    · exact (htri_cyc i (by rw [← h]; exact hij)).elim
    · exact (htri_cyc j (by rw [← h]; exact hij.symm)).elim
  have hbij : Function.Bijective v :=
    (Fintype.bijective_iff_injective_and_card v).2 ⟨hinj, by simp [h5]⟩
  let e := Equiv.ofBijective v hbij
  refine hmap ⟨e.symm, fun x y hxy => ?_⟩
  have hvx : v (e.symm x) = x := e.apply_symm_apply x
  have hvy : v (e.symm y) = y := e.apply_symm_apply y
  have he : G.Adj (v (e.symm x)) (v (e.symm y)) := by
    rwa [hvx, hvy]
  rcases fin5_rel_cases (e.symm x) (e.symm y) with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exfalso; rw [h] at he; exact G.loopless.irrefl _ he
  · exfalso
    have h1 : G.Adj (v (e.symm x)) (v (e.symm x + 1)) := hv (e.symm x)
    have h2 : G.Adj (v (e.symm x + 1)) (v (e.symm x + 2)) := by
      rw [← fin5_add1_1 (e.symm x)]
      exact hv (e.symm x + 1)
    rw [h] at he
    exact tri hG h1 he h2
  · exfalso
    have h1 : G.Adj (v (e.symm y)) (v (e.symm y + 1)) := hv (e.symm y)
    have h2 : G.Adj (v (e.symm y + 1)) (v (e.symm y + 2)) := by
      rw [← fin5_add1_1 (e.symm y)]
      exact hv (e.symm y + 1)
    rw [h] at he
    exact tri hG h1 he.symm h2

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_R2_H1_R1_H1_R1.H1 := by
  intro h1 h2 n V instV hcard G hG hmax hlo hhi hI hnbr hadj hbip hC5 hmap hcol
  classical
  obtain ⟨a, b, c, d, e, hab, hbc, hcd, hde, hea⟩ := hC5
  have hn : 0 < n := by
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨a⟩
    omega
  have hEpos : 0 < G.edgeFinset.card := by
    have : 0 < 125 * G.edgeFinset.card := by
      have : 0 < 271 * n ^ 2 := by positivity
      omega
    omega
  let v5 : Fin 5 → V := ![a, b, c, d, e]
  have hv5 : ∀ i : Fin 5, G.Adj (v5 i) (v5 (i + 1)) := by
    intro i
    fin_cases i
    · exact hab
    · exact hbc
    · exact hcd
    · exact hde
    · exact hea
  have hn2 : 2 ≤ n := two_le_n_of_c5_not_hom hcard hn G hG v5 hv5 hmap
  by_cases hcut : ∃ S : Finset V,
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card ≤ n ^ 2
  · exact hcut
  · have hno_cut : ∀ S : Finset V,
        n ^ 2 < (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card := by
      intro S
      by_contra hle
      exact hcut ⟨S, not_lt.1 hle⟩
    by_cases hdiam : ∀ u v : V, u ≠ v → ¬ G.Adj u v → ∃ w : V, G.Adj u w ∧ G.Adj v w
    · by_cases hdisj : ∃ (W1 W2 : Finset V), Disjoint W1 W2 ∧ ∃ b1 b2 : V → Bool,
          (∀ x ∈ W1, ∀ y ∈ W1, G.Adj x y → b1 x ≠ b1 y) ∧
          (∀ x ∈ W2, ∀ y ∈ W2, G.Adj x y → b2 x ≠ b2 y) ∧
          G.edgeFinset.card ≤ 2 * n ^ 2 + 1 +
            (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ W1)).card +
            (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ W2)).card
      · obtain ⟨W1, W2, hd, b1, b2, hb1, hb2, hcard_le⟩ := hdisj
        obtain ⟨S, hS⟩ := extend_disjoint_bipartite G W1 W2 hd b1 b2 hb1 hb2
        exact ⟨S, by omega⟩
      · have hdisj' : ∀ W1 W2 : Finset V, Disjoint W1 W2 → ∀ b1 b2 : V → Bool,
            (∀ x ∈ W1, ∀ y ∈ W1, G.Adj x y → b1 x ≠ b1 y) →
            (∀ x ∈ W2, ∀ y ∈ W2, G.Adj x y → b2 x ≠ b2 y) →
            2 * n ^ 2 + 1 + (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ W1)).card +
              (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ W2)).card < G.edgeFinset.card := by
          intro W1 W2 hd b1 b2 hb1 hb2
          by_contra hle
          exact hdisj ⟨W1, W2, hd, b1, b2, hb1, hb2, not_lt.1 hle⟩
        have h2215 : 443 * n ^ 2 < 200 * G.edgeFinset.card :=
          lower_density_2215 hcard hn G hG hEpos hno_cut hbip hdisj'
        by_cases hsplit : 2 * G.edgeFinset.card ≤ 5 * n ^ 2
        · exact h1 n V hcard hn2 G hG hmax h2215 hsplit hI hdiam hnbr hadj hdisj'
            ⟨a, b, c, d, e, hab, hbc, hcd, hde, hea⟩ hmap hcol
        · exact h2 n V hcard hn2 G hG hmax (not_le.1 hsplit) hhi hI hdiam hnbr hadj hdisj'
            ⟨a, b, c, d, e, hab, hbc, hcd, hde, hea⟩ hmap hcol
    · push Not at hdiam
      obtain ⟨u, v, hne, hnadj, hno⟩ := hdiam
      obtain ⟨w, hw⟩ := maximal_common_neighbor G hG hmax hne hnadj
      exact (hno w hw.1 hw.2).elim

end OMA.R_Erdos23_erdos_23_R2_H1_R1_H1_R1_H1_R1
