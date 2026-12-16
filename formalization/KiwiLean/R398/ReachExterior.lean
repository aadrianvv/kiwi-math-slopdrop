import KiwiLean.R398.WiredCore
import Mathlib.Probability.Independence.InfinitePi

/-!
# First entry from the exterior and independence of an inner arm

The conditioning event is unchanged by resampling sites strictly more
than one lattice step inside the target disk. The disjoint coordinates
are independent for the actual product site law.
-/

namespace KiwiLean.R398.Arm

open KiwiLean.R404.Triangular Set MeasureTheory ProbabilityTheory
noncomputable section

def outsideLayer (U : Set Site) (L : ℝ) : Set Site :=
  {s | s ∈ U ∧ L-1 < euclideanRadius s}

theorem reach_of_local {U : Set Site} {L : ℝ} {ω ν : Config}
    (same : ∀ s ∈ outsideLayer U L, ω s = ν s) (h : ω ∈ reach U L) : ν ∈ reach U L := by
  obtain ⟨x,⟨y,out,w⟩,le⟩ := h
  have stop (t : Site) (walk : Walk (openSites ω ∪ Uᶜ) y t) :
      ν ∈ reach U L ∨ (t ∈ wired U ν ∧ L < euclideanRadius t) := by
    obtain ⟨_,p⟩ := walk
    induction p with
    | refl =>
      rcases le_or_gt (euclideanRadius y) L with hy|hy
      · exact Or.inl ⟨y,wired_outside out ν,hy⟩
      · exact Or.inr ⟨wired_outside out ν,hy⟩
    | @tail a b _ e ih =>
      rcases ih with ok|⟨wire,far⟩
      · exact Or.inl ok
      have wb : b ∈ wired U ν := by
        by_cases hb : b ∈ U
        · have step := adjacent_euclideanRadius_le (adjacent_symm e.1)
          have bit := same b ⟨hb,by linarith⟩
          exact wired_step wire e.1 (bit.symm.trans (e.2.resolve_right fun he => he hb))
        · exact wired_outside hb ν
      rcases le_or_gt (euclideanRadius b) L with near|away
      · exact Or.inl ⟨b,wb,near⟩
      · exact Or.inr ⟨wb,away⟩
  exact (stop x w).resolve_right fun h => h.2.not_ge le

theorem reach_local {U : Set Site} {L : ℝ} {ω ν : Config}
    (same : ∀ s ∈ outsideLayer U L, ω s = ν s) : ω ∈ reach U L ↔ ν ∈ reach U L :=
  ⟨reach_of_local same,reach_of_local fun s hs => (same s hs).symm⟩

theorem cylinder_pullback {A : Set Site} {E : Set Config} (fin : A.Finite)
    (locality : ∀ ω ν : Config, (∀ s ∈ A, ω s = ν s) → (ω ∈ E ↔ ν ∈ E)) :
    ∃ B : Set (A → Bool), MeasurableSet B ∧
        E = (fun ω : Config => fun x : A => ω x.val) ⁻¹' B := by
  classical
  let _ : Finite A := fin.to_subtype
  let ext : (A → Bool) → Config := fun g s => if hs : s ∈ A then g ⟨s,hs⟩ else false
  refine ⟨ext ⁻¹' E,(Set.to_countable _).measurableSet,?_⟩
  ext ω
  exact locality ω (ext fun x => ω x.val) fun s hs => by simp [ext,hs]

theorem local_independent {A B : Set Site} {E F : Set Config}
    (fA : A.Finite) (fB : B.Finite) (disj : Disjoint A B)
    (locE : ∀ ω ν : Config, (∀ s ∈ A, ω s = ν s) → (ω ∈ E ↔ ν ∈ E))
    (locF : ∀ ω ν : Config, (∀ s ∈ B, ω s = ν s) → (ω ∈ F ↔ ν ∈ F)) :
    (siteLaw critical) (E ∩ F) = (siteLaw critical) E * (siteLaw critical) F := by
  have hind : iIndepFun (fun (x : Site) (ω : Config) => ω x) (siteLaw critical) :=
    iIndepFun_infinitePi (P := fun _ : Site => bernoulliMeasure true false critical)
      (X := fun _ => id) (fun _ => measurable_id)
  have pair := iIndepFun.indepFun_set A B disj hind (fun z => measurable_pi_apply z)
  obtain ⟨E',mE,eE⟩ := cylinder_pullback fA locE
  obtain ⟨F',mF,eF⟩ := cylinder_pullback fB locF
  rw [eE,eF]
  exact pair.meas_inter ⟨_,mE,rfl⟩ ⟨_,mF,rfl⟩

theorem reach_disk_product {U : Set Site} (fin : U.Finite) {r L : ℝ}
    (rp : 0 < r) (sep : r+2 ≤ L) :
    (siteLaw critical).real (reach U L ∩ {ω | EuclideanArm r ω}) =
      (siteLaw critical).real (reach U L) * diskProb r := by
  have fA : (outsideLayer U L).Finite := fin.subset fun _ h => h.1
  have disj : Disjoint (outsideLayer U L) {s | euclideanRadius s < r+1} := by
    refine disjoint_left.mpr ?_
    intro x hx ht
    exact (show euclideanRadius x < r+1 from ht).not_ge (by linarith [hx.2])
  simp only [diskProb,measureReal_def,← ENNReal.toReal_mul]
  exact congrArg ENNReal.toReal (local_independent fA (finite_euclideanDisk _) disj
    (fun _ _ => reach_local) (fun _ _ => euclideanArm_agrees_on_finite_disk rp))

theorem boundary_subset_disk {r : ℝ} {U : Set Site} (sub : disk (r+1) ⊆ U) :
    {ω | BoundaryArm U ω} ⊆ {ω | EuclideanArm r ω} := by
  intro ω h
  obtain ⟨x,hx,_,y,hy,e⟩ := boundary_mem h
  have ge : r+1 < euclideanRadius y := lt_of_not_ge (fun p => hy (sub p))
  exact ⟨x,hx,by linarith [adjacent_euclideanRadius_le e]⟩

end
end KiwiLean.R398.Arm
