import KiwiLean.R404.SwitchJoin
import KiwiLean.R404.SwitchComparison

/-! # The finite cost of shifting four unordered arm starts to four spokes

Every local change is one of finitely many fixed coordinate flips. Under
the critical law each flip preserves the probability of the target event.
-/
noncomputable section
namespace KiwiLean.R404.Triangular.Switch
open Set Function ArmMenger MeasureTheory KiwiLean.R398.Arm
open scoped Classical

variable {B : Set Site}

def swapBits (f : B → Bool) (ω : Config) : Config := fun x =>
  if h : x ∈ B then if f ⟨x,h⟩ then !(ω x) else ω x else ω x

theorem swapBits_inv (f : B → Bool) : Involutive (swapBits f) := by
  intro ω
  funext x
  by_cases h : x ∈ B
  · cases e : f ⟨x,h⟩ <;> simp [swapBits,h,e]
  · simp [swapBits,h]

theorem swapBits_reach {ω ν : Config} (h : EqOn ω ν Bᶜ) :
    ∃ f : B → Bool, swapBits f ω = ν := by
  refine ⟨fun x => decide (ω x ≠ ν x),?_⟩
  funext x
  by_cases mem : x ∈ B
  · cases a : ω x <;> cases b : ν x <;> simp [swapBits,mem,a,b]
  · simp [swapBits,mem,h (show x ∈ Bᶜ from mem)]

theorem micro_stars : ∃ K : ℝ, 0 < K ∧ ∀ s R : ℕ, 1 ≤ s → s ≤ 3 → 12 < R →
    phaseCost critical 2 0 s R ≤ K * (siteLaw critical).real (stars R) := by
  let B := boxAround 0 12
  let : Fintype B := (finite_boxAround 0 12).fintype
  refine ⟨Fintype.card (B → Bool),by positivity,?_⟩
  intro s R _ hs hr
  let E (f : B → Bool) := swapBits f ⁻¹' stars R
  have cover : phaseEvent 2 0 s R ⊆ ⋃ f, E f := by
    intro ω h
    obtain ⟨A⟩ := clipped hs hr (show shellArms 2 ω 0 s R from h)
    obtain ⟨ν,eq,w⟩ := A.join hr
    obtain ⟨f,rfl⟩ := swapBits_reach eq
    exact mem_iUnion.mpr ⟨f,w⟩
  have price (f : B → Bool) : (siteLaw critical).real (E f) =
      (siteLaw critical).real (stars R) := by
    apply critical_involution ((finite_boxAround 0 R).subset sdiff_subset) (swapBits_inv f) _ (stars_reads R)
    intro ω ν he x hx
    simp only [swapBits,he hx]
  apply ((measureReal_mono (μ := siteLaw critical) cover).trans (measureReal_iUnion_fintype_le E)).trans_eq
  simp only [price,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

#print axioms micro_stars
end KiwiLean.R404.Triangular.Switch
