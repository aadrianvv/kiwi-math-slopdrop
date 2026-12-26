import KiwiLean.R033.FourWallRatio
import KiwiLean.R033.CenteredReference
import KiwiLean.R033.PhysicalEscapeBound

/-! A positive leading constant relative to the zero reference law.
The only remaining distributional input is stabilization of finite
initial markings for each fixed softening. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal Topology

theorem centered_ratio_edges {X : Type} [MeasurableSpace X] (V : Measure X) [IsProbabilityMeasure V]
    {A B Z : Set X} (ma : MeasurableSet A) (zp : 0 < V.real Z) (incl : Z ⊆ A)
    {ε : ℝ} (escape : V.real (B \ A) ≤ ε * V.real Z) :
    let q := V.real A / V.real Z * (ProbabilityTheory.cond V A).real B + ε
    V.real B / V.real Z ≤ q ∧ q ≤ V.real B / V.real Z + ε := by
  intro q
  have ap : 0 < V.real A := zp.trans_le (measureReal_mono incl)
  have cond : (ProbabilityTheory.cond V A).real B = V.real (A ∩ B) / V.real A := by
    simp only [Measure.real,cond_apply ma,ENNReal.toReal_mul,ENNReal.toReal_inv,div_eq_mul_inv]
    ring
  have eq : q = V.real (A ∩ B) / V.real Z + ε := by
    unfold q
    rw [cond]
    field_simp
  rw [eq]
  refine ⟨?_,add_le_add (div_le_div_of_nonneg_right (measureReal_mono inter_subset_right)
    zp.le) le_rfl⟩
  have h := measureReal_sdiff_add_inter (μ:=V) (s:=B) ma
  rw [inter_comm B] at h
  apply (div_le_iff₀ zp).mpr
  rw [add_mul,div_mul_cancel₀ _ zp.ne']
  linarith only [h,escape]

theorem centered_reference_ratio (F : FBM.{0} (1/2)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (H : MemLp (fun x : ℝ => x) 2 ν) (m0 : (∫ x, x ∂ν) = 0) (m2 : (∫ x, x^2 ∂ν) = 1)
    (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W]
    (raw : MeasurePreserving (ordinaryPhysicalStream F) W (Measure.infinitePi (fun _ : ℕ => ν)))
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    (good : ∀ᵐ w ∂W, ∀ i : ℕ, fullPrimitiveMatch F (2^i) (w i))
    {γ B : ℝ} (hg : 3 < γ) (bp : 0 < B)
    (I : ∀ i : ℕ, Integrable (fun z : DyadicWorld F => physicalMark F (2^i) (z i)^2) W ∧
      (∫ z, physicalMark F (2^i) (z i)^2 ∂W) ≤ B/((i:ℝ)+1)^γ)
    {d : ℕ → ℕ} (big : Tendsto d atTop atTop) (even : ∀ n, Even (d n)) (d4 : ∀ n, 4 ≤ d n)
    {η : ℝ} (hp : 0 < η)
    (initial : ∀ L : ℝ, 0 ≤ L → InitialMarkLimits F W d L η) :
    let V := Measure.pi fun _ : Fin 3 => W
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n =>
      (Measure.infinitePi (fun _ : ℕ => ν)).real (negativeDegree (d n)) /
      V.real (symmetricFourEvent F (terminalCut (d n)) 0 η)) atTop (𝓝 c) := by
  intro V
  let h := terminalCut ∘ d
  let p n := (Measure.infinitePi (fun _ : ℕ => ν)).real (negativeDegree (d n)) /
    V.real (symmetricFourEvent F (h n) 0 η)
  have grow : Tendsto h atTop atTop := evenQuarter_tendsto.comp big
  have conv : ∃ c : ℝ, Tendsto p atTop (𝓝 c) := by
    apply limit_by_outer_bounds
    intro ε ep
    obtain ⟨L,escape,lp⟩ := ((physical_escape_bound F ν H m2 W raw ind noise good hg bp I hp ep).and
      (eventually_ge_atTop 0)).exists
    obtain ⟨u,_,ratio⟩ := four_wall_ratio_limit F W ind noise big d4 lp hp (initial L lp)
    obtain ⟨b,lim⟩ := centered_conditional_limit F ν H m0 m2 W raw ind noise good hg bp I
      big even d4 lp hp (initial L lp).cylinders
    refine ⟨_,_,(ratio.mul lim).add_const ε,?_⟩
    filter_upwards [big.eventually escape,grow.eventually_ge_atTop 2] with n cost wh
    unfold p
    rw [←physical_negative_mass F ν W raw]
    exact centered_ratio_edges V (symmetricFour_meas ..)
      (symmetric_zero_pos F W ind noise wh η) (symmetric_zero_subset F (h n) lp η) (cost (even n))
  obtain ⟨c,lim⟩ := conv
  obtain ⟨b,bp,low⟩ := centered_reference_lower F ν H m0 m2 W raw ind noise good hg bp I
    big even d4 hp
  refine ⟨c,bp.trans_le (le_of_tendsto_of_tendsto tendsto_const_nhds lim ?_),lim⟩
  filter_upwards [low,grow.eventually_ge_atTop 2] with n hn wh
  exact (le_div_iff₀ (symmetric_zero_pos F W ind noise wh η)).mpr hn

#print axioms centered_reference_ratio
end KiwiLean.R033
