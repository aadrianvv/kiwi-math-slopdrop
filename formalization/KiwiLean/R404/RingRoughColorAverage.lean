import KiwiLean.R404.RingRoughCenterSupport
import KiwiLean.R404.Dec25CorridorPaintLaw

/-! Exact disintegration over the fixed type Fin k → Bool. All marked
squares now have deterministic colours identified by the original
tuple indices, independently of mesh and without any resampling. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Topology Classical

def taggedPaint {k : ℕ} (f : Fin k → Site) (r : ℕ) (σ : Fin k → Bool) (u : Config) : Config :=
  fun z => if z ∈ paintExterior (Finset.univ.image f) r then u z else
    decide (∃ i : Fin k, z ∈ boxAround (f i) r ∧ σ i = true)

theorem coat_restriction (A : Finset Site) (r : ℕ) (u : Config) :
    coat A r u = fixedCoat A r (A.restrict u) u := by
  funext z
  have eq : (∃ i ∈ A, z ∈ boxAround i r ∧ u i = true) ↔
      (∃ i : A, z ∈ boxAround i.val r ∧ A.restrict u i = true) := by
    constructor
    · rintro ⟨i,hi,hx,h⟩
      exact ⟨⟨i,hi⟩,hx,h⟩
    rintro ⟨i,hx,h⟩
    exact ⟨i.val,i.property,hx,h⟩
  simp only [coat,eq]
  rfl

theorem tagged_paint_reindex {k : ℕ} {f : Fin k → Site} (inj : Function.Injective f)
    (r : ℕ) :
    let A := Finset.univ.image f
    ∃ e : (A → Bool) ≃ (Fin k → Bool), ∀ σ, fixedCoat A r σ = taggedPaint f r (e σ) := by
  let A := Finset.univ.image f
  let g : Fin k → A := fun i => ⟨f i,Finset.mem_image_of_mem f (Finset.mem_univ _)⟩
  have onto : Function.Surjective g := by
    intro x
    obtain ⟨i,_,eq⟩ := Finset.mem_image.mp x.property
    exact ⟨i,Subtype.ext eq⟩
  let e := Equiv.ofBijective g ⟨fun _ _ h => inj (congrArg Subtype.val h),onto⟩
  refine ⟨Equiv.arrowCongr e.symm (Equiv.refl Bool),?_⟩
  intro σ
  funext u z
  have eq : (∃ j : A, z ∈ boxAround j.val r ∧ σ j = true) ↔
      (∃ i : Fin k, z ∈ boxAround (f i) r ∧ σ (g i) = true) := by
    constructor
    · rintro ⟨j,hj,h⟩
      obtain ⟨i,rfl⟩ := onto j
      exact ⟨i,hj,h⟩
    rintro ⟨i,hx,h⟩
    exact ⟨g i,hx,h⟩
  change fixedCoat A r σ u z = taggedPaint f r (fun i => σ (g i)) u z
  simp only [fixedCoat,taggedPaint,eq]
  rfl

theorem center_average {k : ℕ} {f : Fin k → Site} (inj : Function.Injective f)
    {R : ℝ} (rp : 0 < R) {L : ℕ} (size : 2*(R+2) ≤ L)
    (sep : Spaced (Finset.univ.image f) (2*L+1)) (s r : ℕ)
    {E : Set Config} {T : Set Site} (tf : T.Finite) (obs : ReadsColors T E) :
    let A := Finset.univ.image f
    Bridge.mass (Rim.rings R s A ∩ (coat A r ⁻¹' E)) =
      (1/2:ℝ)^k * ∑ σ : Fin k → Bool,
        Bridge.mass (Rim.rings R s A ∩ (taggedPaint f r σ ⁻¹' E)) := by
  let A := Finset.univ.image f
  have card : A.card = k := (Finset.card_image_of_injective _ inj).trans (by simp)
  have fin : (disks L A).Finite := A.finite_toSet.biUnion fun _ _ => finite_boxAround _ _
  have law := actual_center_paint_law critical rfl A r fin.sdiff tf
    disjoint_sdiff_right (rings_away rp size s A sep) obs
  have same : coat A r = fun u => fixedCoat A r (A.restrict u) u := funext (coat_restriction A r)
  obtain ⟨e,fix⟩ := tagged_paint_reindex inj r
  rw [← same,card] at law
  refine law.trans (congrArg ((1/2:ℝ)^k * ·) ?_)
  exact Fintype.sum_equiv e _ _ fun σ => by rw [fix σ]; rfl

#print axioms center_average
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
