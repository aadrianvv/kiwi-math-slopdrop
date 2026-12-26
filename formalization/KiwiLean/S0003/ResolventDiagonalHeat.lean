import KiwiLean.S0003.ActualResolventSpectrum
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace KiwiLean.S0003
open ContinuousLinearMap Submodule Function
open scoped RealInnerProductSpace InnerProduct NNReal ENNReal
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

def resolventEigenspace (R : H→L[ℝ] H) (μ : ℝ) : Submodule ℝ H :=
  Module.End.eigenspace (R : H→ₗ[ℝ] H) μ

instance (R : H→L[ℝ] H) (μ : ℝ) : CompleteSpace (resolventEigenspace R μ) := by
  unfold resolventEigenspace
  infer_instance

/-- The actual Hilbert sum of closed eigenspaces of the compact self-adjoint
resolvent. No spectral basis or diagonalization is supplied as a hypothesis. -/
theorem resolvent_hilbert_sum (R : H→L[ℝ] H) (hc : IsCompactOperator R)
    (hs : IsSelfAdjoint R) :
    IsHilbertSum ℝ (fun μ : ℝ => resolventEigenspace R μ)
      (fun μ => (resolventEigenspace R μ).subtypeₗᵢ) := by
  let E := resolventEigenspace R
  apply IsHilbertSum.mkInternal E hs.isSymmetric.orthogonalFamily_eigenspaces
  have C : (⨆ μ, E μ)ᗮ=⊥ := killed_resolvent_spectral_complete R hc hs
  rw [← Submodule.orthogonal_orthogonal_eq_closure,C,Submodule.bot_orthogonal_eq_top]

def resolventCoordinates (R : H→L[ℝ] H) (hc : IsCompactOperator R) (hs : IsSelfAdjoint R) :
    H ≃ₗᵢ[ℝ] lp (fun μ : ℝ => resolventEigenspace R μ) 2 :=
  (resolvent_hilbert_sum R hc hs).linearIsometryEquiv

section Diagonal
variable {ι : Type*} {E : ι→Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℝ (E i)]

private theorem heat_weight_le (rate : ι→ℝ) (hr : ∀ i,0≤rate i) (t : ℝ≥0) (i : ι) :
    |Real.exp (-(rate i)*(t:ℝ))|≤1 := by
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hr i)) t.property)

/-- Multiplication of each actual Hilbert coordinate by its heat factor is
an actual ℓ² vector, obtained directly from domination by the original norm. -/
def diagonalHeat (rate : ι→ℝ) (hr : ∀ i,0≤rate i) (t : ℝ≥0) (x : lp E 2) : lp E 2 :=
  ⟨fun i=> Real.exp (-(rate i)*(t:ℝ)) • x i,
    (lp.memℓp x).mono' fun i => by
      rw [norm_smul,Real.norm_eq_abs]
      simpa using mul_le_mul_of_nonneg_right (heat_weight_le rate hr t i) (norm_nonneg (x i))⟩

theorem diagonalHeat_contract (rate : ι→ℝ) (hr : ∀ i,0≤rate i) (t : ℝ≥0) (x : lp E 2) :
    ‖diagonalHeat rate hr t x‖≤‖x‖ := by
  apply lp.norm_mono (p:=2) (by norm_num)
  intro i
  change ‖Real.exp (-(rate i)*(t:ℝ)) • x i‖≤‖x i‖
  rw [norm_smul,Real.norm_eq_abs]
  simpa using mul_le_mul_of_nonneg_right (heat_weight_le rate hr t i) (norm_nonneg (x i))

theorem diagonalHeat_zero (rate : ι→ℝ) (hr : ∀ i,0≤rate i) (x : lp E 2) :
    diagonalHeat rate hr 0 x=x := by
  apply lp.ext
  funext i
  change Real.exp (-(rate i)*((0:ℝ≥0):ℝ)) • x i=x i
  simp

theorem diagonalHeat_add (rate : ι→ℝ) (hr : ∀ i,0≤rate i) (t s : ℝ≥0) (x : lp E 2) :
    diagonalHeat rate hr (t+s) x=diagonalHeat rate hr t (diagonalHeat rate hr s x) := by
  apply lp.ext
  funext i
  change Real.exp (-(rate i)*((t+s:ℝ≥0):ℝ)) • x i =
    Real.exp (-(rate i)*(t:ℝ)) • (Real.exp (-(rate i)*(s:ℝ)) • x i)
  rw [smul_smul,← Real.exp_add,NNReal.coe_add]
  congr 2
  ring

end Diagonal

/-- Rates of the shifted resolvent's nonzero eigenspaces are μ⁻¹−1.
The max only assigns a harmless rate to eigenspaces which must be zero by
the genuine positive contraction theorem. -/
def shiftedHeatRate (μ : ℝ) := max 0 (μ⁻¹-1)

theorem shiftedHeatRate_nonneg (μ : ℝ) : 0≤shiftedHeatRate μ := le_max_left _ _

def resolventHeat (R : H→L[ℝ] H) (hc : IsCompactOperator R) (hs : IsSelfAdjoint R)
    (t : ℝ≥0) (x : H) : H :=
  let C := resolventCoordinates R hc hs
  C.symm (diagonalHeat shiftedHeatRate shiftedHeatRate_nonneg t (C x))

theorem resolventHeat_contract (R : H→L[ℝ] H) (hc : IsCompactOperator R) (hs : IsSelfAdjoint R)
    (t : ℝ≥0) (x : H) : ‖resolventHeat R hc hs t x‖≤‖x‖ := by
  unfold resolventHeat
  dsimp only
  rw [LinearIsometryEquiv.norm_map]
  exact (diagonalHeat_contract shiftedHeatRate _ t _).trans_eq (LinearIsometryEquiv.norm_map _ x)

theorem resolventHeat_zero (R : H→L[ℝ] H) (hc : IsCompactOperator R) (hs : IsSelfAdjoint R)
    (x : H) : resolventHeat R hc hs 0 x=x := by
  unfold resolventHeat
  dsimp only
  rw [diagonalHeat_zero,LinearIsometryEquiv.symm_apply_apply]

theorem resolventHeat_add (R : H→L[ℝ] H) (hc : IsCompactOperator R) (hs : IsSelfAdjoint R)
    (t s : ℝ≥0) (x : H) : resolventHeat R hc hs (t+s) x=resolventHeat R hc hs t (resolventHeat R hc hs s x) := by
  unfold resolventHeat
  dsimp only
  rw [diagonalHeat_add,LinearIsometryEquiv.apply_symm_apply]

/-- The diagonal heat evolution acts by exp(−(μ⁻¹−1)t) on the literal
nonzero eigenspaces of the positive contraction resolvent. -/
theorem resolventHeat_eigen (R : H→L[ℝ] H) (hc : IsCompactOperator R) (hs : IsSelfAdjoint R)
    (hi : Injective R) (hn : ∀ x,0≤⟪x,R x⟫) (hcon : ‖R‖≤1)
    (t : ℝ≥0) (μ : ℝ) (x : resolventEigenspace R μ) :
    resolventHeat R hc hs t (x:H)=Real.exp (-(μ⁻¹-1)*(t:ℝ)) • (x:H) := by
  classical
  let C := resolventCoordinates R hc hs
  have E : C.symm (lp.single (E:=fun ν:ℝ => ↥(resolventEigenspace R ν)) 2 μ x)=(x:H) :=
    (resolvent_hilbert_sum R hc hs).linearIsometryEquiv_symm_apply_single x
  have Hx : C (x:H)=lp.single (E:=fun ν:ℝ => ↥(resolventEigenspace R ν)) 2 μ x := by rw [← E]; simp
  have Hsingle : diagonalHeat shiftedHeatRate shiftedHeatRate_nonneg t (lp.single (E:=fun ν:ℝ => ↥(resolventEigenspace R ν)) 2 μ x) =
      Real.exp (-(shiftedHeatRate μ)*(t:ℝ)) • lp.single (E:=fun ν:ℝ => ↥(resolventEigenspace R ν)) 2 μ x := by
    apply lp.ext
    funext j
    by_cases h : j=μ
    · subst j
      change Real.exp (-(shiftedHeatRate μ)*(t:ℝ)) • lp.single (E:=fun ν:ℝ => ↥(resolventEigenspace R ν)) 2 μ x μ =
        Real.exp (-(shiftedHeatRate μ)*(t:ℝ)) • lp.single (E:=fun ν:ℝ => ↥(resolventEigenspace R ν)) 2 μ x μ
      rfl
    · change Real.exp (-(shiftedHeatRate j)*(t:ℝ)) • lp.single (E:=fun ν:ℝ => ↥(resolventEigenspace R ν)) 2 μ x j =
        Real.exp (-(shiftedHeatRate μ)*(t:ℝ)) • lp.single (E:=fun ν:ℝ => ↥(resolventEigenspace R ν)) 2 μ x j
      have hz : lp.single (E:=fun ν:ℝ => ↥(resolventEigenspace R ν)) 2 μ x j = 0 :=
        lp.single_apply_ne (E:=fun ν:ℝ => ↥(resolventEigenspace R ν)) 2 μ x h
      rw [hz,smul_zero,smul_zero]
  change C.symm (diagonalHeat shiftedHeatRate _ t (C (x:H))) = _
  rw [Hx,Hsingle,map_smul,E]
  by_cases hz : (x:H)=0
  · simp [hz]
  have he : R (x:H)=μ • (x:H) := Module.End.mem_eigenspace_iff.mp x.property
  obtain ⟨hm,hM⟩ := killed_resolvent_eigenvalue_bounds R hi hn hcon hz he
  have h1 : 1≤μ⁻¹ := (one_le_inv₀ hm).mpr hM
  rw [shiftedHeatRate,max_eq_right (sub_nonneg.mpr h1)]

#print axioms resolvent_hilbert_sum
#print axioms diagonalHeat_add
#print axioms resolventHeat_add
#print axioms resolventHeat_eigen
end
end KiwiLean.S0003
