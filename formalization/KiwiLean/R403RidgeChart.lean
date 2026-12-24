import KiwiLean.R403RidgeJumps
import KiwiLean.R403RidgeFrame
import KiwiLean.R403NormalBandEnergy

/-! # The actual codimension-two normal plane and the four ridge bands

The inclusion J of the double kernel is isometric. Take G = ker J*
and use the orthogonal projections onto the two factors. The parameter
sets for the translated spectral bands are simple translates of the
intrinsic ridge sets, so their Euclidean volumes agree exactly.
-/

set_option autoImplicit false

open Set Module MeasureTheory
open scoped ENNReal
noncomputable section
namespace KiwiLean.R403.RidgeChart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E →L[ℝ] ℝ) (l : f.ker →L[ℝ] ℝ)

def J : l.ker →L[ℝ] E := f.ker.subtypeL.comp l.ker.subtypeL

abbrev L : E →L[ℝ] l.ker :=
  ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := l.ker) (F := E) (J f l)

abbrev G := (L f l).ker

def N : G f l →L[ℝ] E := (G f l).subtypeL

abbrev P : E →L[ℝ] G f l :=
  ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := G f l) (F := E) (N f l)

omit [FiniteDimensional ℝ E] in
theorem inner_J (x y : l.ker) :
    inner ℝ (J f l x) (J f l y) = inner ℝ x y := rfl

theorem inner_N (x y : G f l) :
    inner ℝ (N f l x) (N f l y) = inner ℝ x y := rfl

theorem project_J (x : l.ker) : (L f l) (J f l x) = x := by
  apply ext_inner_right ℝ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left]
  rfl

theorem project_N (x : G f l) : (P f l) (N f l x) = x := by
  apply ext_inner_right ℝ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left]
  rfl

theorem project_NJ (x : l.ker) : (P f l) (J f l x) = 0 := by
  apply ext_inner_right ℝ
  intro y
  have he : inner ℝ x (L f l (N f l y)) = inner ℝ (J f l x) (N f l y) :=
    ContinuousLinearMap.adjoint_inner_right (𝕜 := ℝ) (E := l.ker) (F := E) _ _ _
  rw [ContinuousLinearMap.adjoint_inner_left,← he,
    show (L f l) (N f l y) = 0 from y.property,inner_zero_right,inner_zero_left]

theorem split (x : E) :
    J f l ((L f l) x) + N f l ((P f l) x) = x := by
  let z : G f l := ⟨x - J f l ((L f l) x),by
    change (L f l) (x-J f l ((L f l) x)) = 0
    rw [map_sub,project_J,sub_self]⟩
  have he := project_N f l z
  change (P f l) (x-J f l ((L f l) x)) = z at he
  rw [map_sub,project_NJ,sub_zero] at he
  rw [he]
  exact add_sub_cancel _ _

private theorem codim_one {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] {h : D →L[ℝ] ℝ} (hh : h ≠ 0) :
    1+finrank ℝ h.ker = finrank ℝ D := by
  have hne : h.toLinearMap ≠ 0 := fun he => hh (by ext z; exact LinearMap.congr_fun he z)
  have he := h.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (LinearMap.surjective_of_ne_zero hne),
    finrank_top, Module.finrank_self] at he
  exact he

theorem rank_normal (hf : f ≠ 0) (hl : l ≠ 0) : finrank ℝ (G f l) = 2 := by
  have he := (L f l).toLinearMap.finrank_range_add_finrank_ker
  have hs : Function.Surjective (L f l).toLinearMap :=
    fun x => ⟨J f l x,project_J f l x⟩
  rw [LinearMap.range_eq_top.mpr hs,finrank_top] at he
  have h₁ := codim_one hf
  have h₂ := codim_one hl
  change finrank ℝ (L f l).toLinearMap.ker = 2
  omega

variable {K : Set E} {ι : Type*} {S : Slab E f.ker ι}

def band (K : Set E) (p z : E) : Set l.ker :=
  (fun u => u - (L f l) z) ⁻¹' ridgeSet K f l (p+z)

theorem compact_band (hk : IsCompact K) (p z : E) : IsCompact (band f l K p z) :=
  (Homeomorph.subRight ((L f l) z)).isClosedEmbedding.isCompact_preimage
    (ridgeSet.compact hk f l (p+z))

variable [MeasurableSpace E] [BorelSpace E]

theorem volume_band (K : Set E) (p z : E) :
    volume (band f l K p z) = volume (ridgeSet K f l (p+z)) := by
  unfold band
  simp only [sub_eq_add_neg,measure_preimage_add_right]

theorem mass_band (K : Set E) (p z : E) :
    volume.real (band f l K p z) = ridgeMass K f l (p+z) := by
  rw [ridgeMass,measureReal_def,measureReal_def,volume_band]

omit [MeasurableSpace E] [BorelSpace E] in
theorem fibre_eq (ht : S.tangent = f.ker.subtypeL) (z : E) (s : l.ker) :
    fibreCut (S.tangent s) (S.parallelBand l K z) =
      translatedBand (P f l) (L f l) ((P f l) z)
        (band f l K S.p z) s := by
  ext θ
  unfold Slab.parallelBand
  rw [ht]
  change S.p+(J f l s+θ) ∈ K ∧ (∃ u, z+J f l u = J f l s+θ) ↔
    (P f l) θ = (P f l) z ∧
      S.p+z+J f l (s+(L f l) θ-(L f l) z) ∈ K
  constructor
  · rintro ⟨h,u,hu⟩
    have hg := congrArg (P f l) hu
    rw [map_add,map_add,project_NJ,project_NJ,add_zero,zero_add] at hg
    have he := congrArg (L f l) hu
    rw [map_add,map_add,project_J,project_J] at he
    rw [← he,add_sub_cancel_left,add_assoc,hu]
    exact ⟨hg.symm,h⟩
  rintro ⟨hg,h⟩
  let u := s+(L f l) θ-(L f l) z
  have he : z+J f l u = J f l s + θ := by
    dsimp only [u]
    rw [map_sub,map_add]
    have hθ := split f l θ
    rw [hg] at hθ
    calc
      _ = J f l s + ((J f l ((L f l) θ)) +
          (z - J f l ((L f l) z))) := by abel
      _ = _ := by rw [show z-J f l ((L f l) z) = N f l ((P f l) z)
          from sub_eq_iff_eq_add'.mpr (split f l z).symm,hθ]
  exact ⟨by rw [← he,← add_assoc]; exact h,u,he⟩

end KiwiLean.R403.RidgeChart
