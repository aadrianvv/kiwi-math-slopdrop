import KiwiLean.S0006.RotationAverage
import Mathlib.MeasureTheory.Constructions.Pi

/-! A rotation argument in arbitrary section dimension, using a transverse tube rather
than the exact Grassmannian beta distribution. -/
namespace KiwiLean.S0006.Proportional
open scoped InnerProductSpace ENNReal BigOperators
open Set MeasureTheory MeasureTheory.Measure Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def projectTube (δ : ℝ) (K : Submodule ℝ E) : Set E :=
  {w | ‖Kᗮ.orthogonalProjectionOnto w‖ < δ*‖w‖}

lemma projectTube_measurable (δ : ℝ) (K : Submodule ℝ E) : MeasurableSet (projectTube δ K) :=
  (isOpen_lt Kᗮ.orthogonalProjectionOnto.continuous.norm (continuous_const.mul continuous_norm)).measurableSet

/-- Transverse tubular cap bound, valid for every subspace, without a rank
or linear independence assumption on any presentation of it. -/
theorem projectTube_ball_bound (r δ : ℝ) (hr : 0 < r) (hδ : 0 < δ)
    (K : Submodule ℝ E) :
    ballUniform r E (projectTube δ K) ≤
      ENNReal.ofReal ((2:ℝ)^(Module.finrank ℝ E)*δ^(Module.finrank ℝ Kᗮ)) := by
  let L := Kᗮ
  let φ : E → K × L := WithLp.ofLp ∘ K.orthogonalDecomposition
  have hφ : MeasurePreserving φ volume volume :=
    (WithLp.volume_preserving_ofLp K L).comp K.orthogonalDecomposition.measurePreserving
  have hKL : Module.finrank ℝ K+Module.finrank ℝ L=Module.finrank ℝ E := K.finrank_add_finrank_orthogonal
  let U := closedBall (0:K) r ×ˢ closedBall (0:L) (r*δ)
  let V := closedBall (0:K) (r/2) ×ˢ closedBall (0:L) (r/2)
  have huc : IsCompact U := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hvc : IsCompact V := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hUm : (volume : Measure E) (φ ⁻¹' U) = volume U := by
    calc
      _ = Measure.map φ volume U := (Measure.map_apply hφ.measurable huc.isClosed.measurableSet).symm
      _ = _ := by rw [hφ.map_eq]
  have hVm : (volume : Measure E) (φ ⁻¹' V) = volume V := by
    calc
      _ = Measure.map φ volume V := (Measure.map_apply hφ.measurable hvc.isClosed.measurableSet).symm
      _ = _ := by rw [hφ.map_eq]
  have hsubU : closedBall (0:E) r ∩ projectTube δ K ⊆ φ ⁻¹' U := by
    intro w hw
    have hn : ‖w‖ ≤ r := by simpa [mem_closedBall,dist_zero_right] using hw.1
    have hfirst : ‖(φ w).1‖ ≤ r := by
      change ‖(K.orthogonalDecomposition w).fst‖ ≤ r
      rw [Submodule.fst_orthogonalDecomposition_apply]
      exact (Submodule.norm_orthogonalProjectionOnto_apply_le _ _).trans hn
    have hsecond : ‖(φ w).2‖ ≤ r*δ := by
      change ‖(K.orthogonalDecomposition w).snd‖ ≤ r*δ
      rw [Submodule.snd_orthogonalDecomposition_apply]
      change ‖L.orthogonalProjectionOnto w‖ ≤ _
      exact (le_of_lt hw.2).trans (by rw [mul_comm r δ]; exact mul_le_mul_of_nonneg_left hn hδ.le)
    exact ⟨by simpa [mem_closedBall,dist_zero_right] using hfirst,
      by simpa [mem_closedBall,dist_zero_right] using hsecond⟩
  have hsubV : φ ⁻¹' V ⊆ closedBall (0:E) r := by
    intro w hw
    have h₁ : ‖(φ w).1‖ ≤ r/2 := by simpa [mem_closedBall,dist_zero_right] using hw.1
    have h₂ : ‖(φ w).2‖ ≤ r/2 := by simpa [mem_closedBall,dist_zero_right] using hw.2
    have hnorm : ‖w‖^2 = ‖(φ w).1‖^2+‖(φ w).2‖^2 := by
      rw [← K.orthogonalDecomposition.norm_map w, WithLp.prod_norm_sq_eq_of_L2]; rfl
    have hw' : ‖w‖^2 ≤ r^2 := by
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) h₁ 2, pow_le_pow_left₀ (norm_nonneg _) h₂ 2, sq_nonneg r]
    have hw'' : ‖w‖ ≤ r := (sq_le_sq₀ (norm_nonneg _) hr.le).1 hw'
    simpa [mem_closedBall,dist_zero_right] using hw'' 
  have hUfin : (volume : Measure E) (φ ⁻¹' U) ≠ ⊤ := by rw [hUm]; exact huc.measure_lt_top.ne
  have hfin := ball_mass_finite (E:=E) r
  have hUreal : (volume : Measure E).real (φ ⁻¹' U) = (volume : Measure (K × L)).real U := by simp [measureReal_def,hUm]
  have hVreal : (volume : Measure E).real (φ ⁻¹' V) = (volume : Measure (K × L)).real V := by simp [measureReal_def,hVm]
  have hupper := measureReal_mono (μ := (volume : Measure E)) hsubU hUfin
  have hlower := measureReal_mono (μ := (volume : Measure E)) hsubV hfin
  rw [hUreal] at hupper
  rw [hVreal] at hlower
  have hratio : (volume : Measure (K × L)).real U =
      (2:ℝ)^(Module.finrank ℝ E)*δ^(Module.finrank ℝ L)* (volume : Measure (K × L)).real V := by
    change ((volume : Measure K).prod (volume : Measure L)).real U =
      _ * ((volume : Measure K).prod (volume : Measure L)).real V
    dsimp [U,V]
    rw [measureReal_prod_prod,measureReal_prod_prod,
      addHaar_real_closedBall' _ _ hr.le,addHaar_real_closedBall' _ _ (mul_nonneg hr.le hδ.le),
      addHaar_real_closedBall' _ _ (show 0 ≤ r/2 by positivity),
      addHaar_real_closedBall' _ _ (show 0 ≤ r/2 by positivity),← hKL,pow_add]
    simp only [mul_pow,div_pow]
    field_simp
  apply ballUniform_bound r hr (projectTube_measurable δ K) (by positivity)
  calc
    _ ≤ _ := hupper
    _ = _ := hratio
    _ ≤ (2:ℝ)^(Module.finrank ℝ E)*δ^(Module.finrank ℝ L)*volume.real (closedBall 0 r) :=
      mul_le_mul_of_nonneg_left hlower (by positivity)

/-- A tuple witnesses proximity to its linear span without having to
construct a measurably varying Grassmannian point. -/
def NearK {k : ℕ} (δ : ℝ) (e : E) (x : Fin k → E) : Prop :=
  ∃ a : Fin k → ℝ, ‖e - ∑ i, a i • x i‖ < δ*‖e‖

def jointEvent (k : ℕ) (δ : ℝ) : Set (E × (Fin k → E)) :=
  {p | NearK δ p.1 p.2}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma jointEvent_open (k : ℕ) (δ : ℝ) : IsOpen (jointEvent (E:=E) k δ) := by
  classical
  have heq : jointEvent (E:=E) k δ =
      ⋃ a : Fin k → ℝ, {p : E × (Fin k → E) | ‖p.1 - ∑ i, a i • p.2 i‖ < δ*‖p.1‖} := by
    ext p; simp [jointEvent, NearK]
  rw [heq]
  apply isOpen_iUnion; intro a
  apply isOpen_lt <;> fun_prop

theorem nearK_fixed_tuple (r δ : ℝ) (hr : 0 < r) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    {k : ℕ} (x : Fin k → E) :
    ballUniform r E {e | NearK δ e x} ≤
      ENNReal.ofReal ((2:ℝ)^(Module.finrank ℝ E)*δ^(Module.finrank ℝ E-k)) := by
  classical
  let K := Submodule.span ℝ (range x)
  have hk : Module.finrank ℝ K ≤ k := by simpa [K,Set.finrank] using finrank_range_le_card (R:=ℝ) x
  have hdim := K.finrank_add_finrank_orthogonal
  have hl : Module.finrank ℝ E-k ≤ Module.finrank ℝ Kᗮ := by omega
  have hsub : {e | NearK δ e x} ⊆ projectTube δ K := by
    rintro e ⟨a,ha⟩
    let y := ∑ i, a i • x i
    have hy : y ∈ K := K.sum_mem fun i _ => K.smul_mem (a i) (Submodule.subset_span (mem_range_self i))
    have hz : Kᗮ.orthogonalProjectionOnto y = 0 :=
      Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal (K.le_orthogonal_orthogonal hy)
    change ‖Kᗮ.orthogonalProjectionOnto e‖ < _
    have heq : Kᗮ.orthogonalProjectionOnto e = Kᗮ.orthogonalProjectionOnto (e-y) := by simp [hz]
    rw [heq]
    exact (Submodule.norm_orthogonalProjectionOnto_apply_le _ _).trans_lt ha
  exact (measure_mono hsub).trans ((projectTube_ball_bound r δ hr hδ K).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hδ.le hδ' hl) (by positivity))))

end KiwiLean.S0006.Proportional
