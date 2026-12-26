import KiwiLean.S0003.ResolventHeatDerivative

namespace KiwiLean.S0003
open ContinuousLinearMap Submodule Function
open scoped NNReal ENNReal RealInnerProductSpace InnerProduct
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- At each positive time the actual heat lies in the range of the original
compact shifted resolvent. The preimage is precisely heat minus its strong
derivative. This provides the true weak equation without requiring closedness
of the form domain in the ambient L² norm. -/
theorem resolvent_heat_range (R : H→L[ℝ] H) (hc : IsCompactOperator R)
    (hs : IsSelfAdjoint R) (hi : Injective R)
    (hn : ∀ x,0≤⟪x,R x⟫) (hcon : ‖R‖≤1)
    {t:ℝ} (ht:0<t) (x:H) :
    R (resolventHeat R hc hs (Real.toNNReal t) x-resolventHeatVelocity R hc hs t ht x)
      = resolventHeat R hc hs (Real.toNNReal t) x := by
  let C := resolventCoordinates R hc hs
  let w := diagonalHeat shiftedHeatRate shiftedHeatRate_nonneg (Real.toNNReal t) (C x)
  let v := diagonalHeatVelocity shiftedHeatRate shiftedHeatRate_nonneg t ht (C x)
  let E := resolventEigenspace R
  let I := fun μ : ℝ => (E μ).subtypeₗᵢ
  let Hs := resolvent_hilbert_sum R hc hs
  have H0 : HasSum (fun μ => I μ ((w-v) μ)) (C.symm (w-v)) :=
    Hs.hasSum_linearIsometryEquiv_symm (w-v)
  have H1 : HasSum (fun μ => I μ (w μ)) (C.symm w) :=
    Hs.hasSum_linearIsometryEquiv_symm w
  have H2 := H0.mapL R
  have Eq (μ : ℝ) : R (I μ ((w-v) μ)) = I μ (w μ) := by
    let y : E μ := C x μ
    have eig : R (y:H)=μ • (y:H) := Module.End.mem_eigenspace_iff.mp y.property
    by_cases hz : (y:H)=0
    · have hyy : y=0 := Subtype.ext hz
      change R (I μ (Real.exp (-shiftedHeatRate μ*(Real.toNNReal t:ℝ)) • y -
        ((-shiftedHeatRate μ)*Real.exp (-shiftedHeatRate μ*t)) • y)) =
        I μ (Real.exp (-shiftedHeatRate μ*(Real.toNNReal t:ℝ)) • y)
      simp [hyy]
    · obtain ⟨hp,hm⟩ := killed_resolvent_eigenvalue_bounds R hi hn hcon hz eig
      have hr : shiftedHeatRate μ=μ⁻¹-1 := max_eq_right (sub_nonneg.mpr ((one_le_inv₀ hp).mpr hm))
      change R (Real.exp (-shiftedHeatRate μ*(Real.toNNReal t:ℝ)) • (y:H) -
        ((-shiftedHeatRate μ)*Real.exp (-shiftedHeatRate μ*t)) • (y:H)) =
        Real.exp (-shiftedHeatRate μ*(Real.toNNReal t:ℝ)) • (y:H)
      rw [Real.coe_toNNReal _ ht.le,hr,map_sub,map_smul,map_smul,eig,smul_smul,smul_smul,←sub_smul]
      congr 1
      field_simp [hp.ne']; ring
  have H3 : HasSum (fun μ => I μ (w μ)) (R (C.symm (w-v))) := by
    convert H2 using 1
    funext μ
    exact (Eq μ).symm
  have out := H3.unique H1
  change R (C.symm w-C.symm v)=C.symm w
  rw [←map_sub]
  exact out

/-- The actual weak equation follows from the range identity and the
variational resolvent equation, not from a spectral form hypothesis. -/
theorem resolvent_heat_weak (R : H→L[ℝ] H) (hc : IsCompactOperator R)
    (hs : IsSelfAdjoint R) (hi : Injective R)
    (hn : ∀ x,0≤⟪x,R x⟫) (hcon : ‖R‖≤1)
    (K : Submodule ℝ H) (B : H→H→ℝ)
    (hr : ∀ x,R x∈K)
    (hweak : ∀ x v,v∈K→⟪R x,v⟫+B (R x) v=⟪x,v⟫)
    {t:ℝ} (ht:0<t) (x:H) :
    let u := resolventHeat R hc hs (Real.toNNReal t) x
    let du := resolventHeatVelocity R hc hs t ht x
    u∈K ∧ ∀ v∈K,⟪du,v⟫ = -B u v := by
  dsimp only
  let u := resolventHeat R hc hs (Real.toNNReal t) x
  let du := resolventHeatVelocity R hc hs t ht x
  have e : R (u-du)=u := resolvent_heat_range R hc hs hi hn hcon ht x
  have hu : u∈K := e ▸ hr (u-du)
  refine ⟨hu,fun v hv=>?_⟩
  have H := hweak (u-du) v hv
  rw [e,inner_sub_left] at H
  linarith

#print axioms resolvent_heat_range
#print axioms resolvent_heat_weak
end
end KiwiLean.S0003
