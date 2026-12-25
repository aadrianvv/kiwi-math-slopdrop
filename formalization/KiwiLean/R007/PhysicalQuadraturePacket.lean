import KiwiLean.R007.PhysicalCellQuadrature
import KiwiLean.R007.GaussianCurveVariation

/-! Literal white-noise quadrature, with a single raw-packet envelope
for every integer threshold, costing only a constant in every moment
on every dyadic packet. No independence of the errors is used. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open ProbabilityTheory MeasureTheory Filter Set Finset Real KiwiLean.P4a.Isonormal KiwiLean.R033
open scoped ENNReal NNReal RealInnerProductSpace MeasureTheory ProbabilityTheory

def trueCappedCell (k i : ℕ) (hi : 0 < i) : Lp ℝ 2 (volume:Measure ℝ) :=
  min 1 ((k:ℝ)/i) • unitCellLoad i - quCoeff i k • quLoad i hi

theorem true_cell_ae (k i : ℕ) (hi : 0 < i) :
    ⇑(trueCappedCell k i hi) =ᵐ[volume] (physicalCell i).indicator (fun x : ℝ => min 1 ((k:ℝ)/x)) := by
  let c := min 1 ((k:ℝ)/i)
  let a := quCoeff i k
  have I : ⇑(unitCellLoad i) =ᵐ[volume] (physicalCell i).indicator (fun _ : ℝ => 1) := indicatorConstLp_coeFn
  have H : ⇑(quLoad i hi) =ᵐ[volume] quadratureTail i := MemLp.coeFn_toLp _
  filter_upwards [I,H,Lp.coeFn_smul c (unitCellLoad i),Lp.coeFn_smul a (quLoad i hi),
    Lp.coeFn_sub (c • unitCellLoad i) (a • quLoad i hi)] with x ui qi ei fi bi
  change (c • unitCellLoad i - a • quLoad i hi) x = _
  rw [bi]
  change (c • unitCellLoad i) x - (a • quLoad i hi) x = _
  rw [ei,fi]
  change c * unitCellLoad i x - a * quLoad i hi x = _
  rw [ui,qi]
  by_cases e : x ∈ physicalCell i
  · rw [indicator_of_mem e,indicator_of_mem e,mul_one]
    linarith only [cell_error_identity hi k e]
  · simp [quadratureTail,e]

theorem coeff_le_spatial {L n i : ℕ} (p : 0 < L) (nL : n ≤ L) (hi : i < n) (k : ℕ) :
    |quCoeff (L+i) k| ≤ min 1 ((k:ℝ)/L)*(2*(L:ℝ)) := by
  have l : (0:ℝ) < L := by exact_mod_cast p
  have b : 0 ≤ min 1 ((k:ℝ)/L) := le_min zero_le_one (by positivity)
  by_cases h : k ≤ L+i
  · rw [quCoeff,ite_eq_left h,abs_of_nonneg (Nat.cast_nonneg _)]
    by_cases small : k ≤ L
    · have h' : (k:ℝ) ≤ L := by exact_mod_cast small
      rw [min_eq_right ((div_le_one l).mpr h')]
      calc (k:ℝ) ≤ 2*k := by linarith only [Nat.cast_nonneg (α:=ℝ) k]
           _ = ((k:ℝ)/L)*(2*(L:ℝ)) := by field_simp [l.ne']
    · have k' : (L:ℝ) ≤ k := by exact_mod_cast (Nat.le_of_not_ge small)
      rw [min_eq_left ((one_le_div l).mpr k'),one_mul]
      exact_mod_cast (show k ≤ 2*L by omega)
  · rw [quCoeff,ite_eq_right h,abs_zero]
    exact mul_nonneg b (by positivity)

theorem quad_envelope (L n : ℕ) (pL : 0 < L) (pn : 0 < n) (nL : n ≤ L)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (J : Lp ℝ 2 (volume:Measure ℝ) →ₗᵢ[ℝ] Lp ℝ 2 P)
    (hJ : ∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) :
    let X := fun (i : Fin n) => J (quLoad (L+i.val) (by omega))
    let B := fun z:Ω => (2*(L:ℝ))*(∑i:Fin n,|X i z|)
    Measurable B ∧ (∀z k, |∑i:Fin n,quCoeff (L+i.val) k * X i z| ≤ min 1 ((k:ℝ)/L)*B z) ∧
    ∀p : ℕ, Integrable (fun z => B z^p) P ∧ (∫z,B z^p ∂P) ≤ 2^p*normalMoment p := by
  intro X B
  have l : (0:ℝ) < L := by exact_mod_cast pL
  have m (i : Fin n) : Measurable ⇑(X i) := eval_meas J _
  have s (p : ℕ) : 0 ≤ normalMoment p := integral_nonneg (fun _=>by positivity)
  have f (i : Fin n) (p : ℕ) :
      Integrable (fun z=>|X i z|^p) P ∧ (∫z,|X i z|^p ∂P) ≤ (1/(L:ℝ)^2)^p*normalMoment p := by
    let u := quLoad (L+i.val) (show 0<L+i.val by omega)
    let v := ‖u‖₊^2
    have H := hJ u
    have A:MemLp (fun z:ℝ=>z) p (gaussianReal 0 v):=memLp_id_gaussianReal' p (by simp)
    have I:Integrable (fun z:ℝ=>|z|^p) (gaussianReal 0 v):=by simpa only [Real.norm_eq_abs] using A.integrable_norm_pow'
    have h : ‖u‖ ≤ 1/(L:ℝ)^2 := (qu_norm (show 0<L+i.val by omega)).trans
      (one_div_le_one_div_of_le (sq_pos_of_pos l) (sq_le_sq' (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) i.val]) (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) i.val])))
    have V : √(v:ℝ)=‖u‖ := by change √(‖u‖^2)=‖u‖;exact Real.sqrt_sq (norm_nonneg _)
    change Integrable (fun z=>|J u z|^p) P ∧ _
    refine ⟨H.integrable_comp I,?_⟩
    change (∫z,|J u z|^p ∂P) ≤ _
    have eq : (∫z,|J u z|^p ∂P) = (√(v:ℝ))^p*normalMoment p :=
      (H.integral_comp (f:=fun z:ℝ=>|z|^p) (by fun_prop)).trans (gaussian_moment_scale v p)
    rw [eq,V]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h _) (s p)
  refine ⟨measurable_const.mul (Finset.measurable_fun_sum _ (fun i _=>by simpa only [Real.norm_eq_abs] using (m i).norm)),?_,?_⟩
  · intro z k
    simp only [B,←mul_assoc]
    rw [Finset.mul_sum]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum;intro i _
    rw [abs_mul]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (coeff_le_spatial pL nL i.isLt k) (abs_nonneg (X i z))
  · intro p
    have C := moment_of_sum_abs pn p (fun i=>⇑(X i)) m _ (fun i=>f i p)
    simp only [B,mul_pow,integral_const_mul]
    refine ⟨C.1.const_mul _,(mul_le_mul_of_nonneg_left C.2 (by positivity)).trans ?_⟩
    have h : 2*(L:ℝ)*n*(1/(L:ℝ)^2) ≤ 2 := by
      have N : (n:ℝ) ≤ L := by exact_mod_cast nL
      rw [mul_one_div,div_le_iff₀ (sq_pos_of_pos l)]
      nlinarith only [mul_le_mul_of_nonneg_left N l.le]
    have R := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h p) (s p)
    simpa only [mul_pow,mul_assoc] using R

#print axioms true_cell_ae
#print axioms quad_envelope
end KiwiLean.R007.BlockFourier

