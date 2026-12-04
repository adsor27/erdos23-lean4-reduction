import OMAReductions.R_Erdos23_erdos_23_R2

/-!
Extending a bipartition of an induced subgraph gives a cut with at most half
of the other edges on the same side. In a triangle-free graph, the union of
the neighborhoods of any two vertices induces a bipartite graph.
-/

namespace OMA.R_Erdos23_erdos_23_R2_H1_R1

open SimpleGraph Finset
open scoped Classical

private lemma all_mk {V : Type} (p : V → Prop) (x y : V) :
    (∀ v ∈ s(x, y), p v) ↔ p x ∧ p y := by
  simp only [Sym2.mem_iff]
  constructor
  · intro h
    exact ⟨h x (Or.inl rfl), h y (Or.inr rfl)⟩
  · rintro ⟨hx, hy⟩ v (rfl | rfl) <;> assumption

open OMA.R_Erdos23_erdos_23_R2 (same_mk tri)

lemma extend_cut (half : OMA.R_Erdos23_erdos_23_R2.H2)
    {V : Type} [Fintype V] (G : SimpleGraph V) (A B : Finset V)
    (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (hB : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) :
    ∃ S : Finset V,
      2 * (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card
        + (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ (A ∪ B))).card ≤ G.edgeFinset.card := by
  classical
  let T := A ∪ B
  let outside (e : Sym2 V) := ∀ x ∈ e, x ∉ T
  let Gout := G.deleteEdges (↑(G.edgeFinset.filter fun e => ¬ outside e))
  have hout (inst : Fintype Gout.edgeSet) :
      @SimpleGraph.edgeFinset V Gout inst = G.edgeFinset.filter outside := by
    ext e
    simp only [mem_edgeFinset, Gout, edgeSet_deleteEdges, Set.mem_sdiff, mem_coe,
      mem_filter]
    tauto
  obtain ⟨S, hS⟩ := half V Gout
  rw [hout] at hS
  let same (P : Finset V) (e : Sym2 V) := ∀ x ∈ e, ∀ y ∈ e, (x ∈ P ↔ y ∈ P)
  -- Keep the partition outside T fixed and try both orientations inside T.
  let P := (S \ T) ∪ A
  let Q := (S \ T) ∪ (T \ A)
  have hpoint (e : Sym2 V) (he : e ∈ G.edgeFinset) :
      (if same P e then 1 else 0 : ℕ) + (if same Q e then 1 else 0) +
        (if (∀ x ∈ e, x ∈ T) then 1 else 0) + (if outside e then 1 else 0)
      = 1 + 2 * (if outside e ∧ same S e then 1 else 0) := by
    induction e using Sym2.ind with
    | h x y =>
      have hadj := mem_edgeFinset.mp he
      simp only [same, same_mk, outside, all_mk, P, Q, mem_union, mem_sdiff]
      by_cases hx : x ∈ T <;> by_cases hy : y ∈ T
      · have hc : ¬ (x ∈ A ↔ y ∈ A) := by
          intro h
          by_cases ha : x ∈ A
          · exact hA x ha y (h.mp ha) hadj
          · have hb : y ∉ A := fun hyA => ha (h.mpr hyA)
            exact hB x ((mem_union.mp hx).resolve_left ha)
              y ((mem_union.mp hy).resolve_left hb) hadj
        have hc' : ¬ (x ∉ A ↔ y ∉ A) := fun h => hc (by tauto)
        simp [hx, hy, hc, hc']
      · have hyA : y ∉ A := fun h => hy (mem_union_left B h)
        by_cases ha : x ∈ A <;> by_cases hs : y ∈ S <;> simp [hx, hy, hyA, ha, hs]
      · have hxA : x ∉ A := fun h => hx (mem_union_left B h)
        by_cases ha : y ∈ A <;> by_cases hs : x ∈ S <;> simp [hx, hy, hxA, ha, hs]
      · have hxA : x ∉ A := fun h => hx (mem_union_left B h)
        have hyA : y ∉ A := fun h => hy (mem_union_left B h)
        by_cases hs : (x ∈ S ↔ y ∈ S) <;> simp [hx, hy, hxA, hyA, hs]
  have hcount :
      (G.edgeFinset.filter (same P)).card + (G.edgeFinset.filter (same Q)).card +
        (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ T)).card + (G.edgeFinset.filter outside).card =
        G.edgeFinset.card + 2 * ((G.edgeFinset.filter outside).filter (same S)).card := by
    rw [filter_filter]
    simp only [card_filter]
    rw [card_eq_sum_ones, mul_sum]
    simp only [← sum_add_distrib]
    apply sum_congr rfl
    exact hpoint
  have htotal :
      (G.edgeFinset.filter (same P)).card + (G.edgeFinset.filter (same Q)).card +
        (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ T)).card ≤ G.edgeFinset.card := by
    change ((G.edgeFinset.filter outside).filter (same S)).card ≤
      (G.edgeFinset.filter outside).card / 2 at hS
    omega
  by_cases h : (G.edgeFinset.filter (same P)).card ≤ (G.edgeFinset.filter (same Q)).card
  · refine ⟨P, ?_⟩
    change 2 * (G.edgeFinset.filter (same P)).card +
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ T)).card ≤ G.edgeFinset.card
    omega
  · refine ⟨Q, ?_⟩
    change 2 * (G.edgeFinset.filter (same Q)).card +
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ T)).card ≤ G.edgeFinset.card
    omega

/-- The remaining middle-density case, after ruling out cheap cuts obtained
by extending the bipartition of a union of two neighborhoods. -/
def H1 : Prop :=
  ∀ (n : ℕ) (V : Type) [Fintype V], Fintype.card V = 5 * n →
    ∀ (G : SimpleGraph V), G.CliqueFree 3 →
      (∀ L : SimpleGraph V, G ≤ L → L.CliqueFree 3 → L = G) →
      2 * n ^ 2 ≤ G.edgeFinset.card → G.edgeFinset.card < 5 * n ^ 2 →
      (∀ u v : V, 2 * n ^ 2 + 1 + (G.edgeFinset.filter
        (fun e => ∀ x ∈ e, x ∈ G.neighborFinset u ∪ G.neighborFinset v)).card < G.edgeFinset.card) →
      ∃ S : Finset V,
        (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card ≤ n ^ 2

/-- The elementary half-cut bound, also used in the parent reduction. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    ∃ S : Finset V,
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card ≤
        G.edgeFinset.card / 2

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_R2.H1 := by
  intro remaining half n V instV hcard G hG hmax hlo hhi
  classical
  by_cases h : ∃ u v : V, G.edgeFinset.card ≤
      2 * n ^ 2 + 1 + (G.edgeFinset.filter
        (fun e => ∀ x ∈ e, x ∈ G.neighborFinset u ∪ G.neighborFinset v)).card
  · obtain ⟨u, v, huv⟩ := h
    have independent (w : V) : ∀ x ∈ G.neighborFinset w, ∀ y ∈ G.neighborFinset w,
        ¬ G.Adj x y := by
      intro x hx y hy hxy
      exact tri hG ((mem_neighborFinset _ _ _).1 hx) ((mem_neighborFinset _ _ _).1 hy) hxy
    obtain ⟨S, hS⟩ := extend_cut half G _ _ (independent u) (independent v)
    exact ⟨S, by omega⟩
  · exact remaining n V hcard G hG hmax hlo hhi (by simpa only [not_exists, not_le] using h)

end OMA.R_Erdos23_erdos_23_R2_H1_R1
