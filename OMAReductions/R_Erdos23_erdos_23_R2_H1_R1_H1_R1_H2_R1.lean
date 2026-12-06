import OMAReductions.R_Erdos23_erdos_23_R2_H1_R1_H1_R1

/-!
Upper-middle density reduction for Erdos Problem 23 (3n^2 + 2 < e < 5n^2).
Proves Chen-Jin-Koh (minimum degree > 3N/8 forces a homomorphism to C5),
diameter <= 2 from maximality, and disjoint bipartite subgraph packing, and
splits the remaining range at 4n^2.
-/

namespace OMA.R_Erdos23_erdos_23_R2_H1_R1_H1_R1_H2_R1

open SimpleGraph Finset

lemma h8_bool_le_three (b0 b1 b2 b3 b4 b5 b6 b7 : Bool)
    (h01 : ¬(b0 ∧ b1)) (h12 : ¬(b1 ∧ b2)) (h23 : ¬(b2 ∧ b3)) (h34 : ¬(b3 ∧ b4))
    (h40 : ¬(b4 ∧ b0)) (h54 : ¬(b5 ∧ b4)) (h51 : ¬(b5 ∧ b1)) (h57 : ¬(b5 ∧ b7))
    (h60 : ¬(b6 ∧ b0)) (h62 : ¬(b6 ∧ b2)) (h67 : ¬(b6 ∧ b7)) :
    (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) +
    (if b3 then 1 else 0) + (if b4 then 1 else 0) + (if b5 then 1 else 0) +
    (if b6 then 1 else 0) + (if b7 then 1 else 0) ≤ 3 := by
  have h5 : ∀ a0 a1 a2 a3 a4 : Bool,
      ¬(a0 ∧ a1) → ¬(a1 ∧ a2) → ¬(a2 ∧ a3) → ¬(a3 ∧ a4) → ¬(a4 ∧ a0) →
      (if a0 then 1 else 0) + (if a1 then 1 else 0) + (if a2 then 1 else 0) +
      (if a3 then 1 else 0) + (if a4 then 1 else 0) ≤ 2 := by decide +kernel
  have h1_pair : ∀ a b : Bool, ¬(a ∧ b) → (if a then 1 else 0) + (if b then 1 else 0) ≤ 1 := by
    decide +kernel
  cases b7
  · cases b5
    · cases b6
      · have := h5 b0 b1 b2 b3 b4 h01 h12 h23 h34 h40
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        exact this.trans (by omega)
      · have hb0 : b0 = false := Bool.eq_false_iff.2 fun h => h60 ⟨rfl, h⟩
        have hb2 : b2 = false := Bool.eq_false_iff.2 fun h => h62 ⟨rfl, h⟩
        have := h1_pair b3 b4 h34
        subst hb0; subst hb2
        have hb1 : (if b1 = true then 1 else 0) ≤ 1 := by cases b1 <;> simp
        simp only [Bool.false_eq_true, ↓reduceIte]
        omega
    · cases b6
      · have hb1 : b1 = false := Bool.eq_false_iff.2 fun h => h51 ⟨rfl, h⟩
        have hb4 : b4 = false := Bool.eq_false_iff.2 fun h => h54 ⟨rfl, h⟩
        have := h1_pair b2 b3 h23
        subst hb1; subst hb4
        have hb0 : (if b0 = true then 1 else 0) ≤ 1 := by cases b0 <;> simp
        simp only [Bool.false_eq_true, ↓reduceIte]
        omega
      · have hb0 : b0 = false := Bool.eq_false_iff.2 fun h => h60 ⟨rfl, h⟩
        have hb2 : b2 = false := Bool.eq_false_iff.2 fun h => h62 ⟨rfl, h⟩
        have hb1 : b1 = false := Bool.eq_false_iff.2 fun h => h51 ⟨rfl, h⟩
        have hb4 : b4 = false := Bool.eq_false_iff.2 fun h => h54 ⟨rfl, h⟩
        subst hb0; subst hb1; subst hb2; subst hb4
        have hb3 : (if b3 = true then 1 else 0) ≤ 1 := by cases b3 <;> simp
        simp only [Bool.false_eq_true, ↓reduceIte]
        omega
  · have hb5 : b5 = false := Bool.eq_false_iff.2 fun h => h57 ⟨h, rfl⟩
    have hb6 : b6 = false := Bool.eq_false_iff.2 fun h => h67 ⟨h, rfl⟩
    have := h5 b0 b1 b2 b3 b4 h01 h12 h23 h34 h40
    subst hb5; subst hb6
    simp only [Bool.false_eq_true, ↓reduceIte]
    omega

lemma h8_indep_le_three (s : Fin 8 → Bool)
    (e01 : ¬ (s 0 = true ∧ s 1 = true)) (e12 : ¬ (s 1 = true ∧ s 2 = true))
    (e23 : ¬ (s 2 = true ∧ s 3 = true)) (e34 : ¬ (s 3 = true ∧ s 4 = true))
    (e40 : ¬ (s 4 = true ∧ s 0 = true)) (e54 : ¬ (s 5 = true ∧ s 4 = true))
    (e51 : ¬ (s 5 = true ∧ s 1 = true)) (e57 : ¬ (s 5 = true ∧ s 7 = true))
    (e60 : ¬ (s 6 = true ∧ s 0 = true)) (e62 : ¬ (s 6 = true ∧ s 2 = true))
    (e67 : ¬ (s 6 = true ∧ s 7 = true)) :
    (∑ a : Fin 8, if s a = true then 1 else 0) ≤ 3 := by
  have h := h8_bool_le_three (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7)
    (by simpa using e01) (by simpa using e12) (by simpa using e23) (by simpa using e34)
    (by simpa using e40) (by simpa using e54) (by simpa using e51) (by simpa using e57)
    (by simpa using e60) (by simpa using e62) (by simpa using e67)
  rw [Fin.sum_univ_eight]
  simpa using h

lemma fin5_bool_le_two : ∀ b0 b1 b2 b3 b4 : Bool,
    ¬(b0 ∧ b1) → ¬(b1 ∧ b2) → ¬(b2 ∧ b3) → ¬(b3 ∧ b4) → ¬(b4 ∧ b0) →
    (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) +
    (if b3 then 1 else 0) + (if b4 then 1 else 0) ≤ 2 := by decide +kernel

lemma fin5_indep_le_two (s : Fin 5 → Bool)
    (h : ∀ i : Fin 5, ¬ (s i = true ∧ s (i + 1) = true)) :
    (∑ i : Fin 5, if s i = true then 1 else 0) ≤ 2 := by
  have h' := fin5_bool_le_two (s 0) (s 1) (s 2) (s 3) (s 4)
    (by simpa using h 0) (by simpa using h 1) (by simpa using h 2)
    (by simpa using h 3) (by simpa using h 4)
  rw [Fin.sum_univ_five]
  simpa using h'

lemma fin5_two_nonadj : ∀ a b : Fin 5, a ≠ b → a + 1 ≠ b → b + 1 ≠ a →
    ∃ i : Fin 5, (a = i - 1 ∧ b = i + 1) ∨ (a = i + 1 ∧ b = i - 1) := by decide +kernel

lemma fin5_bool_two_unique : ∀ b0 b1 b2 b3 b4 : Bool,
    ¬(b0 ∧ b1) → ¬(b1 ∧ b2) → ¬(b2 ∧ b3) → ¬(b3 ∧ b4) → ¬(b4 ∧ b0) →
    2 ≤ (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) +
      (if b3 then 1 else 0) + (if b4 then 1 else 0) →
    (b4 && b1 && !b0 && !b2 && !b3) ∨ (b0 && b2 && !b1 && !b3 && !b4) ∨
    (b1 && b3 && !b2 && !b4 && !b0) ∨ (b2 && b4 && !b3 && !b0 && !b1) ∨
    (b3 && b0 && !b4 && !b1 && !b2) := by decide +kernel

lemma fin5_two_classes_unique (s : Fin 5 → Bool)
    (h : ∀ i : Fin 5, ¬ (s i = true ∧ s (i + 1) = true))
    (h2 : 2 ≤ (∑ i : Fin 5, if s i = true then 1 else 0)) :
    ∃ i : Fin 5, ∀ j : Fin 5, s j = true ↔ (j = i - 1 ∨ j = i + 1) := by
  rw [Fin.sum_univ_five] at h2
  have hcases := fin5_bool_two_unique (s 0) (s 1) (s 2) (s 3) (s 4)
    (by simpa using h 0) (by simpa using h 1) (by simpa using h 2)
    (by simpa using h 3) (by simpa using h 4) (by simpa using h2)
  rcases hcases with h0 | h1 | h2' | h3 | h4
  · refine ⟨0, fun j => ?_⟩; fin_cases j <;> simp_all [Fin.ext_iff]
  · refine ⟨1, fun j => ?_⟩; fin_cases j <;> simp_all [Fin.ext_iff]
  · refine ⟨2, fun j => ?_⟩; fin_cases j <;> simp_all [Fin.ext_iff]
  · refine ⟨3, fun j => ?_⟩; fin_cases j <;> simp_all [Fin.ext_iff]
  · refine ⟨4, fun j => ?_⟩; fin_cases j <;> simp_all [Fin.ext_iff]

lemma fin5_diff_classes_have_adj : ∀ i j : Fin 5, i ≠ j →
    ∃ a b : Fin 5, (a = i - 1 ∨ a = i + 1) ∧ (b = j - 1 ∨ b = j + 1) ∧
      (a + 1 = b ∨ b + 1 = a) := by decide +kernel

lemma fin5_cases_rel : ∀ i j : Fin 5,
    i + 1 = j ∨ j + 1 = i ∨ j = i ∨ j = i + 2 ∨ i = j + 2 := by decide +kernel

lemma fin5_add1_add1 : ∀ i : Fin 5, (i + 1) + 1 = i + 2 := by decide +kernel
lemma fin5_add2_add1 : ∀ i : Fin 5, (i + 2) + 1 = i + 3 := by decide +kernel
lemma fin5_add3_add1 : ∀ i : Fin 5, (i + 3) + 1 = i - 1 := by decide +kernel
lemma fin5_sub1_eq_add4 : ∀ i : Fin 5, i - 1 = i + 4 := by decide +kernel
lemma fin5_add1_sub1 : ∀ i : Fin 5, (i + 1) - 1 = i := by decide +kernel
lemma fin5_add2_sub1 : ∀ i : Fin 5, (i + 2) - 1 = i + 1 := by decide +kernel
lemma fin5_add3_sub1 : ∀ i : Fin 5, (i + 3) - 1 = i + 2 := by decide +kernel
lemma fin5_sub1_add1 : ∀ i : Fin 5, (i - 1) + 1 = i := by decide +kernel
lemma fin5_add4_add1 : ∀ i : Fin 5, (i + 4) + 1 = i := by decide +kernel
lemma fin5_add3_add1' : ∀ i : Fin 5, (i + 3) + 1 = i + 4 := by decide +kernel
lemma fin5_ne_sub1_self : ∀ i : Fin 5, i - 1 ≠ i := by decide +kernel
lemma fin5_ne_sub1_add2 : ∀ i : Fin 5, i - 1 ≠ i + 2 := by decide +kernel
lemma fin5_ne_add1_self : ∀ i : Fin 5, i + 1 ≠ i := by decide +kernel
lemma fin5_ne_add1_add2 : ∀ i : Fin 5, i + 1 ≠ i + 2 := by decide +kernel
lemma fin5_ne_add3_self : ∀ i : Fin 5, i + 3 ≠ i := by decide +kernel
lemma fin5_ne_add3_add2 : ∀ i : Fin 5, i + 3 ≠ i + 2 := by decide +kernel
lemma fin5_all_five : ∀ i j : Fin 5,
    j = i ∨ j = i + 2 ∨ j = i + 1 ∨ j = i + 3 ∨ j = i - 1 := by decide +kernel

open scoped Classical
open OMA.R_Erdos23_erdos_23_R2 (same_mk tri)
open OMA.R_Erdos23_erdos_23_R2_H1_R1_H1_R1 (sum_adj_filter_eq_twice_card erase_total extend_color)

def H1 : Prop :=
  ∀ (n : ℕ) (V : Type) [Fintype V], Fintype.card V = 5 * n →
    ∀ (G : SimpleGraph V), G.CliqueFree 3 →
      (∀ L : SimpleGraph V, G ≤ L → L.CliqueFree 3 → L = G) →
      3 * n ^ 2 + 2 < G.edgeFinset.card → G.edgeFinset.card < 4 * n ^ 2 →
      (∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) → I.card < 3 * n) →
      (∃ v : V, 8 * G.degree v ≤ 15 * n) →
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
      ∃ S : Finset V,
        (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card ≤ n ^ 2

def H2 : Prop :=
  ∀ (n : ℕ) (V : Type) [Fintype V], Fintype.card V = 5 * n →
    ∀ (G : SimpleGraph V), G.CliqueFree 3 →
      (∀ L : SimpleGraph V, G ≤ L → L.CliqueFree 3 → L = G) →
      4 * n ^ 2 ≤ G.edgeFinset.card → G.edgeFinset.card < 5 * n ^ 2 →
      (∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) → I.card < 3 * n) →
      (∃ v : V, 8 * G.degree v ≤ 15 * n) →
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

lemma chen_jin_koh_c5_hom {V : Type} [Fintype V] (G : SimpleGraph V) (hG : G.CliqueFree 3)
    (v : Fin 5 → V) (hv : ∀ i : Fin 5, G.Adj (v i) (v (i + 1)))
    (hmin : ∀ x : V, 3 * Fintype.card V < 8 * G.degree x) :
    ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x := by
  classical
  set N := Fintype.card V
  let A (i : Fin 5) : Finset V := univ.filter (fun x => G.Adj x (v (i - 1)) ∧ G.Adj x (v (i + 1)))
  let A_all : Finset V := univ.biUnion A
  let R : Finset V := univ \ A_all
  have hadj_v : ∀ a b : Fin 5, (a + 1 = b ∨ b + 1 = a) → G.Adj (v a) (v b) := by
    intro a b h
    rcases h with rfl | rfl
    · exact hv a
    · exact (hv b).symm
  have hA_disj : ∀ i j : Fin 5, i ≠ j → Disjoint (A i) (A j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    obtain ⟨a, b, ha, hb, hab⟩ := fin5_diff_classes_have_adj i j hij
    have hxi' := (Finset.mem_filter.1 hxi).2
    have hxj' := (Finset.mem_filter.1 hxj).2
    have hxa : G.Adj x (v a) := by rcases ha with rfl | rfl <;> tauto
    have hxb : G.Adj x (v b) := by rcases hb with rfl | rfl <;> tauto
    exact tri hG hxa hxb (hadj_v a b hab)
  have hR_bound : 8 * R.card < N := by
    have hpt : ∀ x : V, (univ.filter (fun i : Fin 5 => G.Adj x (v i))).card +
        (if x ∈ R then 1 else 0) ≤ 2 := by
      intro x
      have hcard2 : (univ.filter (fun i : Fin 5 => G.Adj x (v i))).card ≤ 2 := by
        have hind := fin5_indep_le_two (fun i => decide (G.Adj x (v i))) (fun i h => by
          simp only [decide_eq_true_eq] at h
          exact tri hG h.1 h.2 (hv i))
        rw [Finset.card_filter]
        simpa only [decide_eq_true_eq] using hind
      by_cases hxR : x ∈ R
      · rw [if_pos hxR]
        by_contra hgt
        have heq2 : 1 < (univ.filter (fun i : Fin 5 => G.Adj x (v i))).card := by omega
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 heq2
        have hxa : G.Adj x (v a) := (Finset.mem_filter.1 ha).2
        have hxb : G.Adj x (v b) := (Finset.mem_filter.1 hb).2
        have hab1 : a + 1 ≠ b := fun h => tri hG hxa hxb (hadj_v a b (Or.inl h))
        have hba1 : b + 1 ≠ a := fun h => tri hG hxa hxb (hadj_v a b (Or.inr h))
        obtain ⟨i, hi⟩ := fin5_two_nonadj a b hab hab1 hba1
        have hxAi : x ∈ A i := by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hxa, hxb⟩
          · exact ⟨hxb, hxa⟩
        have hxall : x ∈ A_all := Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hxAi⟩
        exact (Finset.mem_sdiff.1 hxR).2 hxall
      · rw [if_neg hxR]
        omega
    have hsum := Finset.sum_le_sum (s := (univ : Finset V)) fun x _ => hpt x
    simp only [Finset.sum_add_distrib, Finset.card_filter] at hsum
    have hswap : (∑ x : V, ∑ i : Fin 5, if G.Adj x (v i) then 1 else 0) =
        ∑ i : Fin 5, G.degree (v i) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, Finset.card_filter]
      refine Finset.sum_congr rfl fun x _ => by simp only [G.adj_comm x (v i)]
    have hRsum : (∑ x : V, if x ∈ R then 1 else 0) = R.card := by
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hconst : (∑ _x : V, (2 : ℕ)) = 2 * N := by simp [N, mul_comm]
    rw [hswap, hRsum, hconst] at hsum
    have hvsum : 15 * N < 8 * ∑ i : Fin 5, G.degree (v i) := by
      have h0 := hmin (v 0)
      have h1 := hmin (v 1)
      have h2 := hmin (v 2)
      have h3 := hmin (v 3)
      have h4 := hmin (v 4)
      rw [Fin.sum_univ_five]
      omega
    omega
  have hA_card : ∀ i : Fin 5, 4 * (A i).card < N := by
    intro i
    have h12 : Disjoint (A i) (G.neighborFinset (v (i + 2))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hxa := (Finset.mem_filter.1 hx1).2.2
      have hxb := (mem_neighborFinset _ _ _).1 hx2
      have hv12 : G.Adj (v (i + 1)) (v (i + 2)) := by
        rw [← fin5_add1_add1 i]
        exact hv (i + 1)
      exact tri hG hxa hxb.symm hv12
    have h13 : Disjoint (A i) (G.neighborFinset (v (i + 3))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx3
      have hxa := (Finset.mem_filter.1 hx1).2.1
      have hxc := (mem_neighborFinset _ _ _).1 hx3
      exact tri hG hxc.symm hxa (hadj_v (i + 3) (i - 1) (Or.inl (fin5_add3_add1 i)))
    have h23 : Disjoint (G.neighborFinset (v (i + 2))) (G.neighborFinset (v (i + 3))) := by
      rw [Finset.disjoint_left]
      intro x hx2 hx3
      have hv23 : G.Adj (v (i + 2)) (v (i + 3)) := by
        rw [← fin5_add2_add1 i]
        exact hv (i + 2)
      exact tri hG ((mem_neighborFinset _ _ _).1 hx2).symm ((mem_neighborFinset _ _ _).1 hx3).symm hv23
    have hle : (A i).card + G.degree (v (i + 2)) + G.degree (v (i + 3)) ≤ N := by
      rw [← G.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree, add_assoc]
      rw [← Finset.card_union_of_disjoint h23,
        ← Finset.card_union_of_disjoint (Finset.disjoint_union_right.2 ⟨h12, h13⟩)]
      exact Finset.card_le_univ _
    have hm2 := hmin (v (i + 2))
    have hm3 := hmin (v (i + 3))
    omega
  have hno_consec : ∀ (w : V) (i : Fin 5),
      ¬ ((∃ x ∈ A i, G.Adj w x) ∧ (∃ y ∈ A (i + 1), G.Adj w y)) := by
    intro w i ⟨⟨x, hx, hwx⟩, ⟨y, hy, hwy⟩⟩
    let h : Fin 8 → V := ![v i, v (i + 1), v (i + 2), v (i + 3), v (i + 4), x, y, w]
    have hx' := (Finset.mem_filter.1 hx).2
    have hy' := (Finset.mem_filter.1 hy).2
    have h01 : G.Adj (h 0) (h 1) := hv i
    have h12 : G.Adj (h 1) (h 2) := by simpa [h, fin5_add1_add1 i] using hv (i + 1)
    have h23 : G.Adj (h 2) (h 3) := by simpa [h, fin5_add2_add1 i] using hv (i + 2)
    have h34 : G.Adj (h 3) (h 4) := by simpa [h, fin5_add3_add1' i] using hv (i + 3)
    have h40 : G.Adj (h 4) (h 0) := by simpa [h, fin5_add4_add1 i] using hv (i + 4)
    have h54 : G.Adj (h 5) (h 4) := by simpa [h, fin5_sub1_eq_add4 i] using hx'.1
    have h51 : G.Adj (h 5) (h 1) := hx'.2
    have h57 : G.Adj (h 5) (h 7) := hwx.symm
    have h60 : G.Adj (h 6) (h 0) := by simpa [h, fin5_add1_sub1 i] using hy'.1
    have h62 : G.Adj (h 6) (h 2) := by simpa [h, fin5_add1_add1 i] using hy'.2
    have h67 : G.Adj (h 6) (h 7) := hwy.symm
    have hz_le : ∀ z : V, (∑ a : Fin 8, if G.Adj z (h a) then 1 else 0) ≤ 3 := by
      intro z
      have h8 := h8_indep_le_three (fun a => decide (G.Adj z (h a)))
        (by simp only [decide_eq_true_eq]; exact fun ⟨a, b⟩ => tri hG a b h01)
        (by simp only [decide_eq_true_eq]; exact fun ⟨a, b⟩ => tri hG a b h12)
        (by simp only [decide_eq_true_eq]; exact fun ⟨a, b⟩ => tri hG a b h23)
        (by simp only [decide_eq_true_eq]; exact fun ⟨a, b⟩ => tri hG a b h34)
        (by simp only [decide_eq_true_eq]; exact fun ⟨a, b⟩ => tri hG a b h40)
        (by simp only [decide_eq_true_eq]; exact fun ⟨a, b⟩ => tri hG a b h54)
        (by simp only [decide_eq_true_eq]; exact fun ⟨a, b⟩ => tri hG a b h51)
        (by simp only [decide_eq_true_eq]; exact fun ⟨a, b⟩ => tri hG a b h57)
        (by simp only [decide_eq_true_eq]; exact fun ⟨a, b⟩ => tri hG a b h60)
        (by simp only [decide_eq_true_eq]; exact fun ⟨a, b⟩ => tri hG a b h62)
        (by simp only [decide_eq_true_eq]; exact fun ⟨a, b⟩ => tri hG a b h67)
      simpa using h8
    have hsum := Finset.sum_le_sum (s := (univ : Finset V)) fun z _ => hz_le z
    have hswap : (∑ z : V, ∑ a : Fin 8, if G.Adj z (h a) then 1 else 0) =
        ∑ a : Fin 8, G.degree (h a) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, Finset.card_filter]
      refine Finset.sum_congr rfl fun z _ => by simp only [G.adj_comm z (h a)]
    have hconst : (∑ _z : V, (3 : ℕ)) = 3 * N := by simp [N, mul_comm]
    rw [hswap, hconst] at hsum
    have hmin_sum : 24 * N < 8 * ∑ a : Fin 8, G.degree (h a) := by
      have hm : ∀ a : Fin 8, 3 * N < 8 * G.degree (h a) := fun a => hmin (h a)
      rw [Fin.sum_univ_eight]
      have h0 := hm 0; have h1 := hm 1; have h2 := hm 2; have h3 := hm 3
      have h4 := hm 4; have h5 := hm 5; have h6 := hm 6; have h7 := hm 7
      omega
    omega
  have hf_exists : ∀ w : V, ∃ i : Fin 5, ∀ j : Fin 5, (∃ x ∈ A j, G.Adj w x) ↔ (j = i - 1 ∨ j = i + 1) := by
    intro w
    let s : Fin 5 → Bool := fun j => decide (∃ x ∈ A j, G.Adj w x)
    have hs_indep : ∀ j : Fin 5, ¬ (s j = true ∧ s (j + 1) = true) := by
      intro j ⟨hj1, hj2⟩
      simp only [s, decide_eq_true_eq] at hj1 hj2
      exact hno_consec w j ⟨hj1, hj2⟩
    have hs_ge2 : 2 ≤ (∑ j : Fin 5, if s j = true then 1 else 0) := by
      by_contra hlt
      rw [not_le] at hlt
      have hpart : ∀ z ∈ G.neighborFinset w, z ∈ R ∨ ∃ j : Fin 5, s j = true ∧ z ∈ A j := by
        intro z hz
        by_cases hzA : z ∈ A_all
        · obtain ⟨j, _, hzj⟩ := Finset.mem_biUnion.1 hzA
          refine Or.inr ⟨j, ?_, hzj⟩
          simp only [s, decide_eq_true_eq]
          exact ⟨z, hzj, (mem_neighborFinset _ _ _).1 hz⟩
        · exact Or.inl (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hzA⟩)
      have hdeg_le : ∃ j0 : Fin 5, G.degree w ≤ (A j0).card + R.card := by
        have hle1 : (∑ j : Fin 5, if s j = true then 1 else 0) ≤ 1 := Nat.lt_succ_iff.1 hlt
        by_cases h0 : (∑ j : Fin 5, if s j = true then 1 else 0) = 0
        · refine ⟨0, ?_⟩
          have hsub : G.neighborFinset w ⊆ R := by
            intro z hz
            rcases hpart z hz with h | ⟨j, hjs, _⟩
            · exact h
            · have hle_sum : (if s j = true then 1 else 0) ≤
                  ∑ k : Fin 5, if s k = true then 1 else 0 :=
                Finset.single_le_sum (f := fun k => if s k = true then 1 else 0)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
              simp only [hjs, ↓reduceIte] at hle_sum
              linarith
          rw [← G.card_neighborFinset_eq_degree]
          exact (Finset.card_le_card hsub).trans (Nat.le_add_left _ _)
        · have hex : ∃ j0 : Fin 5, s j0 = true := by
            by_contra hnone
            push Not at hnone
            have : (∑ j : Fin 5, if s j = true then 1 else 0) = 0 :=
              Finset.sum_eq_zero fun j _ => by simp [hnone j]
            exact h0 this
          obtain ⟨j0, hj0⟩ := hex
          refine ⟨j0, ?_⟩
          have huniq : ∀ j : Fin 5, s j = true → j = j0 := by
            intro j hj
            by_contra hne
            have hsum2 : (if s j = true then 1 else 0) + (if s j0 = true then 1 else 0) ≤
                ∑ k : Fin 5, if s k = true then 1 else 0 := by
              have hsub : ({j, j0} : Finset (Fin 5)) ⊆ univ := Finset.subset_univ _
              have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => if s k = true then 1 else 0)
                hsub (fun _ _ _ => Nat.zero_le _)
              rwa [Finset.sum_pair hne] at this
            simp only [hj, hj0, ↓reduceIte] at hsum2
            linarith
          have hsub : G.neighborFinset w ⊆ A j0 ∪ R := by
            intro z hz
            rcases hpart z hz with h | ⟨j, hjs, hzj⟩
            · exact Finset.mem_union_right _ h
            · rw [huniq j hjs] at hzj
              exact Finset.mem_union_left _ hzj
          rw [← G.card_neighborFinset_eq_degree]
          exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      obtain ⟨j0, hj0⟩ := hdeg_le
      have hmw := hmin w
      have hmA := hA_card j0
      omega
    obtain ⟨i, hi⟩ := fin5_two_classes_unique s hs_indep hs_ge2
    refine ⟨i, fun j => ?_⟩
    simpa [s] using hi j
  let f : V → Fin 5 := fun w => Classical.choose (hf_exists w)
  have hf : ∀ (w : V) (j : Fin 5), (∃ x ∈ A j, G.Adj w x) ↔ (j = f w - 1 ∨ j = f w + 1) :=
    fun w => Classical.choose_spec (hf_exists w)
  have hnot_eq : ∀ u w : V, G.Adj u w → f u ≠ f w := by
    intro u w huw heq
    set i := f u
    have hdisj_uw : Disjoint (G.neighborFinset u) (G.neighborFinset w) := by
      rw [Finset.disjoint_left]
      intro z hzu hzw
      exact tri hG ((mem_neighborFinset _ _ _).1 hzu).symm ((mem_neighborFinset _ _ _).1 hzw).symm huw
    have hsub_side (x : V) (hx : f x = i) :
        G.neighborFinset x ⊆ A (i - 1) ∪ A (i + 1) ∪ R := by
      intro z hz
      by_cases hzA : z ∈ A_all
      · obtain ⟨j, _, hzj⟩ := Finset.mem_biUnion.1 hzA
        have hex : ∃ y ∈ A j, G.Adj x y := ⟨z, hzj, (mem_neighborFinset _ _ _).1 hz⟩
        have hj := (hf x j).1 hex
        rw [hx] at hj
        rcases hj with rfl | rfl
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hzj)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hzj)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hzA⟩)
    have hsub_u := hsub_side u rfl
    have hsub_w := hsub_side w heq.symm
    have hle : G.degree u + G.degree w ≤ (A (i - 1)).card + (A (i + 1)).card + R.card := by
      rw [← G.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree,
        ← Finset.card_union_of_disjoint hdisj_uw]
      have hun := Finset.card_le_card (Finset.union_subset hsub_u hsub_w)
      exact hun.trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have hmu := hmin u
    have hmw := hmin w
    have hm1 := hA_card (i - 1)
    have hm2 := hA_card (i + 1)
    omega
  have hnot_two : ∀ u w : V, G.Adj u w → f w ≠ f u + 2 := by
    intro u w huw heq
    set i := f u
    have hAall_disj_R : Disjoint A_all R := disjoint_sdiff_self_right
    have hAall_union_R : A_all.card + R.card = N := by
      have := Finset.card_sdiff_add_card_inter (univ : Finset V) A_all
      have hinter : (univ : Finset V) ∩ A_all = A_all := Finset.univ_inter A_all
      change R.card + (univ ∩ A_all).card = N at this
      rw [hinter] at this
      omega
    have hdeg_split (x : V) :
        G.degree x = (G.neighborFinset x ∩ A_all).card + (G.neighborFinset x ∩ R).card := by
      rw [← G.card_neighborFinset_eq_degree]
      have hun : G.neighborFinset x = (G.neighborFinset x ∩ A_all) ∪ (G.neighborFinset x ∩ R) := by
        ext z
        simp only [Finset.mem_union, Finset.mem_inter, mem_neighborFinset, R, Finset.mem_sdiff,
          Finset.mem_univ, true_and]
        tauto
      have hdj : Disjoint (G.neighborFinset x ∩ A_all) (G.neighborFinset x ∩ R) :=
        (Finset.disjoint_of_subset_left Finset.inter_subset_right
          (Finset.disjoint_of_subset_right Finset.inter_subset_right hAall_disj_R))
      conv_lhs => rw [hun, Finset.card_union_of_disjoint hdj]
    have huA : G.neighborFinset u ∩ A_all ⊆ A (i - 1) ∪ A (i + 1) := by
      intro z hz
      obtain ⟨hzu, hzA⟩ := Finset.mem_inter.1 hz
      obtain ⟨j, _, hzj⟩ := Finset.mem_biUnion.1 hzA
      rcases (hf u j).1 ⟨z, hzj, (mem_neighborFinset _ _ _).1 hzu⟩ with rfl | rfl
      · exact Finset.mem_union_left _ hzj
      · exact Finset.mem_union_right _ hzj
    have hwA : G.neighborFinset w ∩ A_all ⊆ A (i + 1) ∪ A (i + 3) := by
      intro z hz
      obtain ⟨hzw, hzA⟩ := Finset.mem_inter.1 hz
      obtain ⟨j, _, hzj⟩ := Finset.mem_biUnion.1 hzA
      have hj := (hf w j).1 ⟨z, hzj, (mem_neighborFinset _ _ _).1 hzw⟩
      rw [heq] at hj
      rw [fin5_add2_sub1 i, fin5_add2_add1 i] at hj
      rcases hj with rfl | rfl
      · exact Finset.mem_union_left _ hzj
      · exact Finset.mem_union_right _ hzj
    have hvA : G.neighborFinset (v (i + 1)) ∩ A_all ⊆ A i ∪ A (i + 2) := by
      intro z hz
      obtain ⟨hzv, hzA⟩ := Finset.mem_inter.1 hz
      obtain ⟨j, _, hzj⟩ := Finset.mem_biUnion.1 hzA
      have hadj_vz : G.Adj (v (i + 1)) z := (mem_neighborFinset _ _ _).1 hzv
      have hzj' := (Finset.mem_filter.1 hzj).2
      rcases fin5_all_five i j with rfl | rfl | rfl | rfl | rfl
      · exact Finset.mem_union_left _ hzj
      · exact Finset.mem_union_right _ hzj
      · rw [fin5_add1_sub1 i] at hzj'
        exact (tri hG (hv i).symm hadj_vz hzj'.1.symm).elim
      · rw [fin5_add3_sub1 i, ← fin5_add1_add1 i] at hzj'
        exact (tri hG (hv (i + 1)) hadj_vz hzj'.1.symm).elim
      · rw [fin5_sub1_add1 i] at hzj'
        exact (tri hG (hv i) hzj'.2.symm hadj_vz).elim
    have hdisj_uwA : Disjoint (G.neighborFinset u ∩ A_all) (G.neighborFinset w ∩ A_all) := by
      rw [Finset.disjoint_left]
      intro z hzu hzw
      exact tri hG ((mem_neighborFinset _ _ _).1 (Finset.mem_inter.1 hzu).1).symm
        ((mem_neighborFinset _ _ _).1 (Finset.mem_inter.1 hzw).1).symm huw
    have hdisj_uvA : Disjoint (G.neighborFinset u ∩ A_all) (G.neighborFinset (v (i + 1)) ∩ A_all) := by
      refine Finset.disjoint_of_subset_left huA (Finset.disjoint_of_subset_right hvA ?_)
      refine Finset.disjoint_union_left.2
        ⟨Finset.disjoint_union_right.2 ⟨hA_disj _ _ (fin5_ne_sub1_self i), hA_disj _ _ (fin5_ne_sub1_add2 i)⟩,
         Finset.disjoint_union_right.2 ⟨hA_disj _ _ (fin5_ne_add1_self i), hA_disj _ _ (fin5_ne_add1_add2 i)⟩⟩
    have hdisj_wvA : Disjoint (G.neighborFinset w ∩ A_all) (G.neighborFinset (v (i + 1)) ∩ A_all) := by
      refine Finset.disjoint_of_subset_left hwA (Finset.disjoint_of_subset_right hvA ?_)
      refine Finset.disjoint_union_left.2
        ⟨Finset.disjoint_union_right.2 ⟨hA_disj _ _ (fin5_ne_add1_self i), hA_disj _ _ (fin5_ne_add1_add2 i)⟩,
         Finset.disjoint_union_right.2 ⟨hA_disj _ _ (fin5_ne_add3_self i), hA_disj _ _ (fin5_ne_add3_add2 i)⟩⟩
    have hA_sum : (G.neighborFinset u ∩ A_all).card + (G.neighborFinset w ∩ A_all).card +
        (G.neighborFinset (v (i + 1)) ∩ A_all).card ≤ A_all.card := by
      rw [← Finset.card_union_of_disjoint hdisj_uwA,
        ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨hdisj_uvA, hdisj_wvA⟩)]
      exact Finset.card_le_card (Finset.union_subset (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right) Finset.inter_subset_right)
    have hdisj_uwR : Disjoint (G.neighborFinset u ∩ R) (G.neighborFinset w ∩ R) := by
      rw [Finset.disjoint_left]
      intro z hzu hzw
      exact tri hG ((mem_neighborFinset _ _ _).1 (Finset.mem_inter.1 hzu).1).symm
        ((mem_neighborFinset _ _ _).1 (Finset.mem_inter.1 hzw).1).symm huw
    have hR_sum1 : (G.neighborFinset u ∩ R).card + (G.neighborFinset w ∩ R).card ≤ R.card := by
      rw [← Finset.card_union_of_disjoint hdisj_uwR]
      exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
    have hR_sum2 : (G.neighborFinset (v (i + 1)) ∩ R).card ≤ R.card :=
      Finset.card_le_card Finset.inter_subset_right
    have htot : G.degree u + G.degree w + G.degree (v (i + 1)) ≤ N + R.card := by
      rw [hdeg_split u, hdeg_split w, hdeg_split (v (i + 1))]
      omega
    have hmu := hmin u
    have hmw := hmin w
    have hmv := hmin (v (i + 1))
    omega
  refine ⟨f, fun x y hxy => ?_⟩
  rcases fin5_cases_rel (f x) (f y) with h1 | h2 | h3 | h4 | h5
  · exact Or.inl h1
  · exact Or.inr h2
  · exact (hnot_eq x y hxy h3.symm).elim
  · exact (hnot_two x y hxy h4).elim
  · exact (hnot_two y x hxy.symm h5).elim

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_R2_H1_R1_H1_R1.H2 := by
  intro h1 h2 n V instV hcard G hG hmax hlo hhi hI hnbr hadj hbip hC5 hmap
  classical
  by_cases hmin : ∃ v : V, 8 * G.degree v ≤ 15 * n
  · by_cases hdiam : ∀ u v : V, u ≠ v → ¬ G.Adj u v → ∃ w : V, G.Adj u w ∧ G.Adj v w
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
        by_cases hmid : G.edgeFinset.card < 4 * n ^ 2
        · exact h1 n V hcard G hG hmax hlo hmid hI hmin hdiam hnbr hadj hdisj' hC5 hmap
        · exact h2 n V hcard G hG hmax (not_lt.1 hmid) hhi hI hmin hdiam hnbr hadj hdisj' hC5 hmap
    · push Not at hdiam
      obtain ⟨u, v, hne, hnadj, hno⟩ := hdiam
      obtain ⟨w, hw⟩ := maximal_common_neighbor G hG hmax hne hnadj
      exact (hno w hw.1 hw.2).elim
  · push Not at hmin
    have hmin' : ∀ x : V, 3 * Fintype.card V < 8 * G.degree x := by
      intro x
      rw [hcard]
      have hx := hmin x
      omega
    obtain ⟨a, b, c, d, e, hab, hbc, hcd, hde, hea⟩ := hC5
    let v : Fin 5 → V := ![a, b, c, d, e]
    have hv : ∀ i : Fin 5, G.Adj (v i) (v (i + 1)) := by
      intro i
      fin_cases i
      · exact hab
      · exact hbc
      · exact hcd
      · exact hde
      · exact hea
    exact (hmap (chen_jin_koh_c5_hom G hG v hv hmin')).elim

end OMA.R_Erdos23_erdos_23_R2_H1_R1_H1_R1_H2_R1

