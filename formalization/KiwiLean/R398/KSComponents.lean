import KiwiLean.R398.KSHalfGraph
import Mathlib.Combinatorics.SimpleGraph.Matching

/-! # Connected components in an even half-edge configuration
Selecting just one component preserves zero boundary, with exactly
the same edge bits there. A finite simple even graph of max degree
three is made of cycles and isolated vertices. -/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.KS

open Set
open scoped BigOperators Classical
noncomputable section

namespace HalfGraph

variable {V E : Type*} (g : HalfGraph V E) [Fintype E]

def componentBits (σ : E → ZMod 2) (root : V) (e : E) : ZMod 2 :=
  if (g.selected σ).Reachable root (g.left e) then σ e else 0

omit [Fintype E] in
theorem reach_left_iff_of_incident {σ : E → ZMod 2} {root x : V} {e : E}
    (h : g.Incident x e) (on : σ e=1) :
    (g.selected σ).Reachable root (g.left e) ↔ (g.selected σ).Reachable root x := by
  rcases h with l|r
  · rw [← l]
  · rw [← r]
    have ad : (g.selected σ).Adj (g.left e) (g.right e) := ⟨e,Or.inl ⟨rfl,rfl⟩,on⟩
    exact ⟨fun p => p.trans ad.reachable,fun p => p.trans ad.symm.reachable⟩

theorem component_boundary (σ : E → ZMod 2) (root x : V) :
    g.boundary (g.componentBits σ root) x =
      if (g.selected σ).Reachable root x then g.boundary σ x else 0 := by
  rw [HalfGraph.boundary,HalfGraph.boundary]
  by_cases hx : (g.selected σ).Reachable root x
  · rw [ite_eq_left hx]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : g.Incident x e
    · simp only [h,ite_true]
      rcases bit_cases (σ e) with zero|one
      · simp [componentBits,zero]
      · simp [componentBits,(g.reach_left_iff_of_incident h one).mpr hx]
    · simp [h]
  · rw [ite_eq_right hx]
    apply Finset.sum_eq_zero
    intro e _
    by_cases h : g.Incident x e
    · simp only [h,ite_true]
      rcases bit_cases (σ e) with zero|one
      · simp [componentBits,zero]
      · have no : ¬ (g.selected σ).Reachable root (g.left e) :=
          fun hl => hx ((g.reach_left_iff_of_incident h one).mp hl)
        rw [componentBits,ite_eq_right no]
    · simp [h]

def componentLoop (ξ : LoopFibre g 0) (root : V) : LoopFibre g 0 :=
  ⟨g.componentBits ξ.val root,by
    funext x
    rw [g.component_boundary,ξ.property,Pi.zero_apply,ite_self]⟩

theorem degree_two_of_touched {σ : E → ZMod 2} {x : V} (host : g.hostDegree x≤3)
    (even : g.boundary σ x=0) (touches : ∃ e, g.picked σ x e) : g.selectedDegree σ x=2 := by
  have ub := g.unmarked_degree host even
  have pb : 0<g.selectedDegree σ x := by
    obtain ⟨e,he⟩ := touches
    exact Finset.card_pos.mpr ⟨e,g.picked_iff_mem.mp he⟩
  have eq := congrArg ZMod.val ((g.boundary_eq_degree σ x).symm.trans even)
  rw [ZMod.val_natCast,ZMod.val_zero] at eq
  omega

def other (x : V) (e : E) : V := if g.left e=x then g.right e else g.left e

omit [Fintype E] in
theorem joins_other {x : V} {e : E} (h : g.Incident x e) : g.Joins e x (g.other x e) := by
  rcases h with l|r
  · exact Or.inl ⟨l,by simp [other,l]⟩
  · have ne : g.left e≠x := fun h => g.proper e (h.trans r.symm)
    exact Or.inr ⟨by simp [other,ne],r⟩

def NoParallel : Prop := ∀ {e f : E} {x y : V}, g.Joins e x y → g.Joins f x y → e=f

theorem ncard_neighbors [Fintype V] (simple : g.NoParallel) (σ : E → ZMod 2) (x : V) :
    ((g.selected σ).neighborSet x).ncard=g.selectedDegree σ x := by
  have maps (e : g.pickedSet σ x) : g.other x e.val ∈ (g.selected σ).neighborSet x := by
    have facts := g.picked_iff_mem.mpr e.property
    exact ⟨_,g.joins_other facts.1,facts.2⟩
  let f (e : g.pickedSet σ x) : (g.selected σ).neighborSet x := ⟨_,maps e⟩
  have inj : Function.Injective f := by
    intro e e' eq
    apply Subtype.ext
    have E₀ := g.joins_other (g.picked_iff_mem.mpr e.property).1
    have E₁ := g.joins_other (g.picked_iff_mem.mpr e'.property).1
    have v := congrArg Subtype.val eq
    change g.other x e.val = g.other x e'.val at v
    exact simple E₀ (v.symm ▸ E₁)
  have surj : Function.Surjective f := by
    intro y
    obtain ⟨e,link,mark⟩ := y.property
    have inc := (g.joins_incident link).1
    exact ⟨⟨e,g.picked_iff_mem.mp ⟨inc,mark⟩⟩,
      Subtype.ext (g.otherEnd_unique (g.joins_other inc) link)⟩
  rw [← Set.fintypeCard_eq_ncard,← Fintype.card_congr (Equiv.ofBijective f ⟨inj,surj⟩),
    Fintype.card_coe]
  rfl

theorem even_isCycles [Fintype V] (simple : g.NoParallel) (host : ∀ x, g.hostDegree x≤3)
    (ξ : LoopFibre g 0) : (g.selected ξ.val).IsCycles := by
  intro x hn
  obtain ⟨y,e,link,on⟩ := hn
  rw [g.ncard_neighbors simple]
  exact g.degree_two_of_touched (host _) (congrFun ξ.property x) ⟨e,(g.joins_incident link).1,on⟩

#print axioms component_boundary
#print axioms even_isCycles

end HalfGraph
end
end KiwiLean.R398.Arm.Transform.Stop.Peel.KS
