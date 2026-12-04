import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

namespace Erdos23EdgeBlockCover

open SimpleGraph Finset

def block (c : Fin 5) : Bool := c.val ≥ 2
def side (c : Fin 5) : Bool := c.val % 2 == 1

def keeps (a b : Fin 5) : Prop :=
  a ≠ 4 ∧ b ≠ 4 ∧ block a = block b

private lemma side_ne {a b : Fin 5} (ha : a ≠ 4) (hb : b ≠ 4)
    (h : a ≠ b) (hs : block a = block b) : side a ≠ side b := by
  fin_cases a <;> fin_cases b <;> simp_all [block, side]


/-- The graph with the two matchings, off-diagonal cross edges and two stars for r = 4. -/
def adjacent (a b : Fin 14) : Prop :=
  let arc (x y : Fin 14) :=
    (x.val < 4 ∧ (y.val = x.val + 4 ∨ y.val = x.val + 8 ∨ y.val = 12 ∨ y.val = 13)) ∨
    (4 ≤ x.val ∧ x.val < 8 ∧ 8 ≤ y.val ∧ y.val < 12 ∧ y.val ≠ x.val + 4)
  arc a b ∨ arc b a

def firstLabels (v : Fin 14) : Fin 5 := ![0,1,3,2,1,0,2,3,1,0,2,3,4,4] v
def secondLabels (v : Fin 14) : Fin 5 := ![0,0,0,0,2,2,2,2,3,3,3,3,1,1] v

-- Use an explicit decision procedure so the finite check can kernel-reduce.
instance (a b : Fin 14) : Decidable (adjacent a b) := by unfold adjacent; infer_instance
instance (a b : Fin 5) : Decidable (keeps a b) := by unfold keeps; infer_instance

private lemma r4_cover : ∀ a b : Fin 14, adjacent a b →
    (firstLabels a = 4 ∨ firstLabels a ≠ firstLabels b) ∧
    (secondLabels a = 4 ∨ secondLabels a ≠ secondLabels b) ∧
    (keeps (firstLabels a) (firstLabels b) ∨ keeps (secondLabels a) (secondLabels b)) := by
  decide +kernel

open scoped Classical

/-- The two bipartite blocks condition at the third leaf. -/
def disjointBipartiteBound {V : Type} [Fintype V] (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∀ W₁ W₂ : Finset V, Disjoint W₁ W₂ → ∀ b₁ b₂ : V → Bool,
    (∀ x ∈ W₁, ∀ y ∈ W₁, G.Adj x y → b₁ x ≠ b₁ y) →
    (∀ x ∈ W₂, ∀ y ∈ W₂, G.Adj x y → b₂ x ≠ b₂ y) →
    2 * n ^ 2 + 1 + (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ W₁)).card +
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ W₂)).card < G.edgeFinset.card

/-- Two pairs of disjoint induced bipartite blocks covering all edges force this density. Label 4 omits a vertex. -/
theorem density_of_block_cover {V : Type} [Fintype V] (G : SimpleGraph V) (n : ℕ)
    (c₁ c₂ : V → Fin 5)
    (hp₁ : ∀ x y, G.Adj x y → c₁ x = 4 ∨ c₁ x ≠ c₁ y)
    (hp₂ : ∀ x y, G.Adj x y → c₂ x = 4 ∨ c₂ x ≠ c₂ y)
    (cover : ∀ x y, G.Adj x y → keeps (c₁ x) (c₁ y) ∨ keeps (c₂ x) (c₂ y))
    (hblocks : disjointBipartiteBound G n) : 4 * n ^ 2 + 4 ≤ G.edgeFinset.card := by
  let retained (color : V → Fin 5) : Finset (Sym2 V) :=
    G.edgeFinset.filter (fun e => (∀ x ∈ e, color x ≠ 4) ∧ (∀ x ∈ e, ∀ y ∈ e, block (color x) = block (color y)))
  have hret (color : V → Fin 5) (hproper : ∀ x y, G.Adj x y → color x = 4 ∨ color x ≠ color y) :
      2 * n ^ 2 + 1 + (retained color).card < G.edgeFinset.card := by
    let W₁ := (univ : Finset V).filter (fun x => color x ≠ 4 ∧ block (color x) = false)
    let W₂ := (univ : Finset V).filter (fun x => color x ≠ 4 ∧ block (color x) = true)
    have hW₁ {x : V} : x ∈ W₁ ↔ color x ≠ 4 ∧ block (color x) = false := by simp [W₁]
    have hW₂ {x : V} : x ∈ W₂ ↔ color x ≠ 4 ∧ block (color x) = true := by simp [W₂]
    have hd : Disjoint W₁ W₂ := by
      rw [Finset.disjoint_left]
      intro x hx hy
      have := (hW₁.1 hx).2.symm.trans (hW₂.1 hy).2
      contradiction
    have hb := hblocks W₁ W₂ hd (fun x => side (color x)) (fun x => side (color x))
      (fun x hx y hy hxy => side_ne (hW₁.1 hx).1 (hW₁.1 hy).1 ((hproper x y hxy).resolve_left (hW₁.1 hx).1) ((hW₁.1 hx).2.trans (hW₁.1 hy).2.symm))
      (fun x hx y hy hxy => side_ne (hW₂.1 hx).1 (hW₂.1 hy).1 ((hproper x y hxy).resolve_left (hW₂.1 hx).1) ((hW₂.1 hx).2.trans (hW₂.1 hy).2.symm))
    have hs : retained color ⊆
        G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ W₁) ∪
        G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ W₂) := by
      intro e he
      induction e using Sym2.ind with
      | h a b =>
        have hh := (Finset.mem_filter.1 he).2
        have hm : a ∈ s(a,b) := Sym2.mem_mk_left a b
        have hEdge := (Finset.mem_filter.1 he).1
        cases h : block (color a)
        · exact Finset.mem_union_left _ (Finset.mem_filter.2
            ⟨hEdge, fun x hx => hW₁.2 ⟨hh.1 x hx, (hh.2 x hx a hm).trans h⟩⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.2
            ⟨hEdge, fun x hx => hW₂.2 ⟨hh.1 x hx, (hh.2 x hx a hm).trans h⟩⟩)
    have hc := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
    omega
  have h₁ := hret c₁ hp₁
  have h₂ := hret c₂ hp₂
  have hcover : G.edgeFinset ⊆ retained c₁ ∪ retained c₂ := by
    intro e he
    induction e using Sym2.ind with
    | h a b =>
      have hab : G.Adj a b := by rwa [mem_edgeFinset, mem_edgeSet] at he
      have cover := cover a b hab
      have retain (c : V → Fin 5) (h : keeps (c a) (c b)) :
          s(a,b) ∈ retained c := by
        refine Finset.mem_filter.2 ⟨he, ?_⟩
        rcases h with ⟨ha, hb, heq⟩
        constructor
        · intro x hx
          rcases Sym2.mem_iff.1 hx with rfl | rfl
          · exact ha
          · exact hb
        · intro x hx y hy
          rcases Sym2.mem_iff.1 hx with rfl | rfl <;>
            rcases Sym2.mem_iff.1 hy with rfl | rfl <;>
            first | rfl | exact heq | exact heq.symm
      exact cover.elim (fun h => Finset.mem_union_left _ (retain c₁ h))
        (fun h => Finset.mem_union_right _ (retain c₂ h))
  have hc := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  omega

theorem density_of_r4_template {V : Type} [Fintype V] (G : SimpleGraph V) (n : ℕ)
    (f : V → Fin 14) (hf : ∀ x y, G.Adj x y → adjacent (f x) (f y))
    (hblocks : disjointBipartiteBound G n) : 4 * n ^ 2 + 4 ≤ G.edgeFinset.card :=
  density_of_block_cover G n (firstLabels ∘ f) (secondLabels ∘ f)
    (fun x y h => (r4_cover _ _ (hf x y h)).1)
    (fun x y h => (r4_cover _ _ (hf x y h)).2.1)
    (fun x y h => (r4_cover _ _ (hf x y h)).2.2) hblocks

end Erdos23EdgeBlockCover

#print axioms Erdos23EdgeBlockCover.density_of_r4_template
