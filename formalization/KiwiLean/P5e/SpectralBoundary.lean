import KiwiLean.P5e.SpectralProfile
import Mathlib.Topology.MetricSpace.Equicontinuity

/-! A uniform gap at the entire lateral boundary: from any point near K,
a fixed positive spherical cap lands inside K. Iteration includes the
vertex, with no boundary Harnack theorem. -/
namespace KiwiLean.P5e.Cone.Caps
open MeasureTheory Metric Set Filter KiwiLean.P5e.Squash
open scoped ENNReal Topology
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {K : Set E} {v z : E}

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem inner_cap (hk : Pointed K) (hv : v ∈ interior K) (hn : v ≠ 0) :
    ∃ w : Surface E, ∃ δ > 0, δ ≤ 1 ∧ closedBall w.val (2*δ) ⊆ K := by
  have hp := norm_pos_iff.mpr hn
  let w : Surface E := ⟨‖v‖⁻¹ • v,mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne'])⟩
  have hu : (fun x : E ↦ ‖v‖ • x) ⁻¹' interior K ∈ 𝓝 w.val :=
    (continuous_const.smul continuous_id).continuousAt.preimage_mem_nhds
      (isOpen_interior.mem_nhds (by
        change ‖v‖ • ‖v‖⁻¹ • v ∈ interior K
        rwa [smul_inv_smul₀ hp.ne']))
  obtain ⟨r,hr,he⟩ := nhds_basis_closedBall.mem_iff.mp hu
  refine ⟨w,min 1 (r/2),by positivity,min_le_left _ _,fun x hx ↦ ?_⟩
  have hi : ‖v‖ • x ∈ interior K := he (closedBall_subset_closedBall
    (by linarith only [min_le_right (1:ℝ) (r/2)]) hx)
  have hh := hk.smul ‖v‖⁻¹ (by positivity) _ (interior_subset hi)
  rwa [inv_smul_smul₀ hp.ne'] at hh

theorem boundary_step (hk : Pointed K) {w : Surface E} {δ : ℝ} (_hd : 0 < δ)
    (hd' : δ ≤ 1) (hw : closedBall w.val (2*δ) ⊆ K) (hz : z ∈ K)
    {R M : ℝ} (hr : 0 < R) (hu : closedBall z R ⊆ closedBall (0:E) 2)
    {f : E → ℝ} (h : Profile K f) (hb : ∀ y ∈ closedBall z R, f y ≤ M)
    {x : E} (hx : x ∈ closedBall z (δ/2*R)) :
    f x ≤ (angle E).real (ball w δ)ᶜ * M := by
  let r := R/2
  have hr' : 0 < r := by unfold r; positivity
  have hd₀ : dist x z ≤ δ*r := by
    unfold r
    linarith only [mem_closedBall.mp hx]
  have ha : closedBall x r ⊆ closedBall z R := by
    intro y hy
    refine (dist_triangle y x z).trans ?_
    have he := mul_le_mul_of_nonneg_right hd' hr'.le
    linarith only [mem_closedBall.mp hy,hd₀,he,show r = R/2 from rfl]
  have hb' (u : Surface E) (hu' : u ∈ ball w δ) : x+r • u.val ∈ K := by
    have hu'' : dist u.val w.val < δ := hu'
    have hh : r⁻¹ • (x-z) + u.val ∈ closedBall w.val (2*δ) := by
      rw [mem_closedBall,dist_eq_norm,add_sub_assoc]
      apply (norm_add_le _ _).trans
      rw [norm_smul,Real.norm_of_nonneg (by positivity),← dist_eq_norm,← dist_eq_norm]
      have ht := (inv_mul_le_iff₀ hr').mpr (show dist x z ≤ r*δ by rw [mul_comm]; exact hd₀)
      linarith only [ht,hu'']
    have hh' := hk.add_mem hz (hk.smul r hr'.le _ (hw hh))
    rwa [smul_add,smul_inv_smul₀ hr'.ne',← add_assoc,show z+(x-z) = x by abel] at hh'
  refine (h.sub x r hr' (ha.trans hu)).trans ?_
  unfold avg
  rw [← smul_eq_mul,← integral_indicator_const M measurableSet_ball.compl]
  refine integral_mono (h.angle_int x r)
    ((integrable_const M).indicator measurableSet_ball.compl) (fun u ↦ ?_)
  by_cases hh : u ∈ ball w δ
  · rw [indicator_of_notMem (notMem_compl_iff.mpr hh),h.zero _ (hb' u hh)]
  rw [indicator_of_mem (show u ∈ (ball w δ)ᶜ from hh)]
  apply hb
  apply ha
  rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hr'.le,
    mem_sphere_zero_iff_norm.mp u.property,mul_one]

theorem equi_boundary {ι : Type*} {F : ι → E → ℝ} (hk : Pointed K)
    (hv : v ∈ interior K) (hn : v ≠ 0) (h : ∀ i, Profile K (F i))
    {M : ℝ} (hb : ∀ i, ∀ x ∈ closedBall (0:E) (3/2), F i x ≤ M)
    (hz : z ∈ K) (hz' : z ∈ closedBall (0:E) 1) : EquicontinuousAt F z := by
  obtain ⟨w,δ,hd,hd',hw⟩ := inner_cap hk hv hn
  let b := (angle E).real (ball w δ)ᶜ
  have h₀ : 0 ≤ b := measureReal_nonneg
  have h₁ : b < 1 := by
    unfold b
    rw [probReal_compl_eq_one_sub measurableSet_ball]
    exact sub_lt_self _ (ENNReal.toReal_pos (measure_ball_pos _ _ hd).ne' (measure_ne_top _ _))
  let R := fun n : ℕ ↦ (δ/2)^n * (1/2:ℝ)
  have hp (n : ℕ) : 0 < R n := by unfold R; positivity
  have hu (n : ℕ) : closedBall z (R n) ⊆ closedBall (0:E) (3/2) := by
    intro x hx
    refine (dist_triangle x z 0).trans ?_
    have hh : R n ≤ 1/2 := mul_le_of_le_one_left (by norm_num)
      (pow_le_one₀ (by positivity) (by linarith) : (δ/2)^n ≤ 1)
    linarith only [hh,mem_closedBall.mp hx,mem_closedBall.mp hz']
  have he (n : ℕ) : ∀ i, ∀ x ∈ closedBall z (R n), F i x ≤ b^n * M := by
    induction n with
    | zero =>
      rw [pow_zero,one_mul]
      exact fun i x hx ↦ hb i x (hu 0 hx)
    | succ n ih =>
      intro i x hx
      rw [pow_succ',mul_assoc]
      apply boundary_step hk hd hd' hw hz (hp n)
        ((hu n).trans (closedBall_subset_closedBall (by norm_num))) (h i) (ih i)
      simpa only [R,pow_succ',mul_assoc] using hx
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  obtain ⟨n,hs⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one h₀ h₁).mul_const M
    |>.eventually (gt_mem_nhds (show 0*M < ε by simpa using hε))).exists
  refine ⟨R n,hp n,fun x hx i ↦ ?_⟩
  rw [(h i).zero z hz,dist_zero_left,Real.norm_of_nonneg ((h i).nonneg _)]
  exact (he n i x hx.le).trans_lt hs

#print axioms equi_boundary
end
end KiwiLean.P5e.Cone.Caps
