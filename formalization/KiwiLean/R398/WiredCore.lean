import KiwiLean.R398.ArmMeasure
import KiwiLean.R398.ArmRadius

/-!
# Wired exploration and the one-arm conditioning event

Every exterior site is declared white. The wired set consists exactly
of sites reachable from that exterior. Delete the wired set and all
its neighbors, then retain only the component of the origin.
-/

namespace KiwiLean.R398.Arm

open KiwiLean.R404.Triangular Set MeasureTheory Metric
noncomputable section

def wired (U : Set Site) (ω : Config) : Set Site :=
  {x | ∃ y ∉ U, Walk (openSites ω ∪ Uᶜ) y x}

def residual (U : Set Site) (ω : Config) : Set Site :=
  {x | x ∉ wired U ω ∧ ∀ y, adjacent x y → y ∉ wired U ω}

def core (U : Set Site) (ω : Config) : Set Site :=
  {x | Walk (residual U ω) 0 x}

def reach (U : Set Site) (L : ℝ) : Set Config :=
  {ω | ∃ x ∈ wired U ω, euclideanRadius x ≤ L}

theorem wired_outside {U : Set Site} {x : Site} (h : x ∉ U) (ω : Config) :
    x ∈ wired U ω := ⟨x,h,Walk.refl (Or.inr h)⟩

theorem wired_append {U : Set Site} {x y : Site} {ω : Config} (hx : x ∈ wired U ω)
    (w : Walk (openSites ω ∪ Uᶜ) x y) : y ∈ wired U ω := by
  obtain ⟨s,h,hw⟩ := hx
  exact ⟨s,h,hw.trans w⟩

theorem wired_step {U : Set Site} {x y : Site} {ω : Config} (hx : x ∈ wired U ω)
    (e : adjacent x y) (hy : y ∈ openSites ω) : y ∈ wired U ω := by
  obtain ⟨s,h,hw⟩ := hx
  exact ⟨s,h,hw.tail e (Or.inl hy)⟩

theorem core_subset (U : Set Site) (ω : Config) : core U ω ⊆ U := by
  intro x hx
  exact by_contra fun h => (Walk.target_mem hx).1 (wired_outside h ω)

theorem walk_to_exit {x y : Site} {V A : Set Site} (hx : x ∈ A)
    (w : Walk V x y) (out : y ∉ A) :
    ∃ t ∈ A, Walk (V ∩ A) x t ∧ ∃ q ∉ A, adjacent t q := by
  have stop (z : Site) (w : Walk V x z) :
      (∃ t ∈ A, Walk (V ∩ A) x t ∧ ∃ q ∉ A, adjacent t q) ∨ Walk (V ∩ A) x z := by
    obtain ⟨xv,h⟩ := w
    induction h with
    | refl => exact Or.inr (Walk.refl ⟨xv,hx⟩)
    | @tail a b _ e ih =>
      rcases ih with ok|prev
      · exact Or.inl ok
      by_cases yes : b ∈ A
      · exact Or.inr (prev.tail e.1 ⟨e.2,yes⟩)
      · exact Or.inl ⟨a,prev.target_mem.2,prev,b,yes,e.1⟩
  exact (stop y w).resolve_right fun h => out h.target_mem.2

theorem boundary_iff_wired {U : Set Site} {ω : Config} (h0 : 0 ∈ U) :
    BoundaryArm U ω ↔ 0 ∈ wired U ω := by
  constructor
  · rintro ⟨x,_,w,y,out,e⟩
    exact wired_append (wired_step (wired_outside out ω) (adjacent_symm e) w.target_mem.1)
      ((walk_reverse w).mono fun _ h => Or.inl h.1)
  · rintro ⟨y,out,w⟩
    obtain ⟨x,hx,w',b⟩ := walk_to_exit h0 (walk_reverse w) out
    exact ⟨x,hx,w'.mono (V := openSites ω ∩ U) (fun _ h => ⟨h.1.resolve_right (fun k => k h.2),h.2⟩),b⟩

theorem boundary_subset_reach {U : Set Site} {L : ℝ} (h0 : 0 ∈ U) (lp : 0 ≤ L) :
    {ω | BoundaryArm U ω} ⊆ reach U L := by
  intro ω h
  exact ⟨0,(boundary_iff_wired h0).mp h,euclideanRadius_zero.trans_le lp⟩

theorem reach_pos {U : Set Site} {L : ℝ} (dom : Domain U) (lp : 0 ≤ L) :
    0 < (siteLaw critical).real (reach U L) :=
  (arm_pos dom).trans_le (measureReal_mono (boundary_subset_reach dom.2.1 lp))

theorem wired_local {U : Set Site} {ω ν : Config} (same : ∀ s ∈ U, ω s = ν s) :
    wired U ω = wired U ν := by
  have eq : openSites ω ∪ Uᶜ = openSites ν ∪ Uᶜ := by
    ext x
    by_cases h : x ∈ U
    · simp [openSites,h,same x h]
    · simp [h]
  unfold wired
  rw [eq]

theorem core_local {U : Set Site} {ω ν : Config} (same : ∀ s ∈ U, ω s = ν s) :
    core U ω = core U ν := by
  unfold core residual
  rw [wired_local same]

theorem finite_local_measurable {α : Type*} [MeasurableSpace α] {f : Config → α}
    {U : Set Site} (finite : U.Finite) (loc : ∀ ω ν : Config, (∀ s ∈ U, ω s = ν s) → f ω = f ν) :
    Measurable f := by
  classical
  let _ : Finite U := finite.to_subtype
  let cut : (U → Bool) → Config := fun g s => if hs : s ∈ U then g ⟨s,hs⟩ else false
  let proj : Config → (U → Bool) := fun ω s => ω s
  have hc : Measurable (f ∘ cut) := measurable_of_countable _
  have hp : Measurable proj := Measurable.of_eval fun s => measurable_pi_apply s.val
  have eq : f = (f ∘ cut) ∘ proj := by
    funext ω
    exact loc _ _ fun s hs => by simp [cut,proj,hs]
  rw [eq]
  exact hc.comp hp

theorem reach_measurable {U : Set Site} (finite : U.Finite) (L : ℝ) : MeasurableSet (reach U L) := by
  classical
  let f : Config → Bool := fun ω => decide (ω ∈ reach U L)
  have mf : Measurable f := by
    apply finite_local_measurable finite
    intro ω ν same
    apply Bool.eq_iff_iff.mpr
    simp [f,reach,wired_local same]
  have eq : reach U L = f ⁻¹' {true} := by ext; simp [f]
  rw [eq]
  exact (measurableSet_singleton true).preimage mf

end
end KiwiLean.R398.Arm
