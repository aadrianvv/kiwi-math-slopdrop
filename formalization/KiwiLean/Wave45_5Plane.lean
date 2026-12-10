module

public import KiwiLean.Wave45_5Planar
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Analysis.Normed.Module.Basic

@[expose] public section
namespace KiwiLean.Wave45_5

/-- A drawing of a simple graph by simple continuous arcs in the plane. Each
edge is parametrized in both orientations; only the parameter interval [0,1]
is used. -/
structure PlaneDrawing {V : Type*} (G : SimpleGraph V) where
  point : V → ℝ × ℝ
  injective : Function.Injective point
  arc : V → V → ℝ → ℝ × ℝ
  continuous : ∀ a b, G.Adj a b → ContinuousOn (arc a b) (Set.Icc 0 1)
  simple : ∀ a b, G.Adj a b → Set.InjOn (arc a b) (Set.Icc 0 1)
  start : ∀ a b, G.Adj a b → arc a b 0 = point a
  finish : ∀ a b, G.Adj a b → arc a b 1 = point b
  reverse : ∀ a b, G.Adj a b → ∀ t ∈ Set.Icc (0:ℝ) 1, arc b a (1-t) = arc a b t
  vertex_on_edge : ∀ a b, G.Adj a b → ∀ c, ∀ t ∈ Set.Icc (0:ℝ) 1,
    point c = arc a b t → c=a ∨ c=b
  edge_intersection : ∀ a b c d, G.Adj a b → G.Adj c d → s(a,b) ≠ s(c,d) →
    ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ u ∈ Set.Icc (0:ℝ) 1, arc a b t = arc c d u →
      ∃ v, (v=a ∨ v=b) ∧ (v=c ∨ v=d) ∧ arc a b t = point v

def Planar {V : Type*} (G : SimpleGraph V) : Prop := Nonempty (PlaneDrawing G)

/-- The geometric witnesses of the lower bound also give topological drawings. -/
theorem planar_of_straight {V : Type*} {G : SimpleGraph V} (hd : HasStraightLineDrawing G) :
    Planar G := by
  obtain ⟨D⟩ := hd
  refine ⟨⟨D.point,D.injective,(fun a b => AffineMap.lineMap (D.point a) (D.point b)),
    ?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro a b _
    change ContinuousOn (fun t : ℝ => AffineMap.lineMap (D.point a) (D.point b) t) _
    simp only [AffineMap.lineMap_apply_module]
    fun_prop
  · intro a b hab
    exact (AffineMap.lineMap_injective (k:=ℝ) (D.injective.ne hab.ne)).injOn
  · intros; apply AffineMap.lineMap_apply_zero
  · intros; apply AffineMap.lineMap_apply_one
  · intros; apply AffineMap.lineMap_apply_one_sub
  · intro a b hab c t ht h
    exact D.vertex_on_edge a b hab c (h ▸ lineMap_mem_segment ℝ _ _ ht)
  · intro a b c d hab hcd hne t ht u hu eq
    exact D.edge_intersection _ _ _ _ hab hcd hne _ (lineMap_mem_segment ℝ _ _ ht)
      (eq ▸ lineMap_mem_segment ℝ _ _ hu)

/-- Fáry's theorem for finite simple planar graphs. -/
def FaryStraightening : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Planar G → HasStraightLineDrawing G

#print axioms planar_of_straight
end KiwiLean.Wave45_5
