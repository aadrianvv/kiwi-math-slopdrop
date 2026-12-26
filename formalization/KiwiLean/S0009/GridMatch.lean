import KiwiLean.S0009.GridCLT
import KiwiLean.S0009.GridTime

/-! A weak coupling criterion sufficient for transferring deterministic
inequalities. No measurable choice of pairs is needed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory ProbabilityTheory
open scoped Topology
open scoped NNReal

def gridPoints (w : Path) (K m : ℕ) (i : Fin K) : ℝ :=
  (position w (i.val*m) : ℝ)/√(↑(K*m:ℕ):ℝ)

lemma gridPoints_meas (K m : ℕ) : Measurable (fun w => gridPoints w K m) := by
  apply Measurable.of_eval
  intro i
  exact ((measurable_of_countable (fun z : ℤ => (z:ℝ))).comp
    (position_meas _)).div_const _

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → ℝ} {μ : Measure Path} [IsProbabilityMeasure μ]

def sample (X : ℝ≥0 → Ω → ℝ) (ω : Ω) (t : ℝ) := X t.toNNReal ω

theorem grid_match (B : IsBrownianReal X P) (S : Simple μ)
    {A : Set Ω} {D : ℕ → Set Path} (c : ∀ ω ∈ A, Continuous (sample X ω))
    {u : ℝ} (p : 1-u < P.real A) (q : ∀ᶠ n in atTop, u ≤ μ.real (D n))
    {ε : ℝ} (ep : 0 < ε) :
    ∃ n : ℕ, ∃ w ∈ D n, ∃ ω ∈ A, Tracked w n (sample X ω) ε := by
  let δ := ε/3
  have dp : 0 < δ := by unfold δ;linarith
  obtain ⟨b,hb,hb'⟩ := exists_between p
  let F (K : ℕ) := {ω ∈ A | UniformStep (sample X ω) δ K}
  have E : ∀ᶠ K : ℕ in atTop, b < P.real (F K) :=
    eventual_mass hb' (fun ω h => step_of_continuous (c ω h) dp)
  obtain ⟨K,g,kp,l⟩ := (E.and ((eventually_gt_atTop 0).and
    ((grid_decay dp).eventually (gt_mem_nhds (show 0 < b-(1-u) by linarith))))).exists
  let Y : Ω → Fin K → ℝ := fun ω i => X (i.val/(K:ℝ≥0)) ω
  let U := ⋃ ω ∈ F K, Metric.ball (Y ω) δ
  have hu : IsOpen U := isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball
  have v : b < P.real {ω | Y ω ∈ U} := by
    refine g.trans_le (measureReal_mono ?_)
    exact fun ω h => mem_iUnion₂.mpr ⟨ω,h,Metric.mem_ball_self dp⟩
  have T : Tendsto (fun m : ℕ => K*m) atTop atTop := by
    apply tendsto_atTop_mono' _ _ tendsto_id
    exact Eventually.of_forall fun m => Nat.le_mul_of_pos_left m kp
  obtain ⟨m,M,h,r,mp⟩ := ((grid_clt B S kp hu v).and
    ((S.grid_bound δ K).and ((T.eventually q).and (eventually_gt_atTop 0)))).exists
  let W := {w | gridPoints w K m ∈ U}
  have H : MeasurableSet W := hu.measurableSet.preimage (gridPoints_meas K m)
  have L : b < μ.real W := M
  have J : μ.real (poorGrid K m δ) < b-(1-u) := h.trans_lt l
  obtain ⟨w,hw,qw,pw⟩ : ∃ w ∈ D (K*m), w ∈ W ∧ w ∉ poorGrid K m δ := by
    by_contra! h
    have d : D (K*m) ⊆ Wᶜ ∪ poorGrid K m δ :=
      fun w hw => or_iff_not_imp_left.mpr fun t => h w hw (not_not.mp t)
    have z := (r.trans (measureReal_mono d)).trans (measureReal_union_le _ _)
    rw [probReal_compl_eq_one_sub H] at z
    linarith
  obtain ⟨ω,hω,o⟩ := mem_iUnion₂.mp qw
  refine ⟨K*m,w,hw,ω,hω.1,?_⟩
  rw [show ε = 3*δ by unfold δ;ring]
  apply tracked_grid kp mp hω.2 pw
  intro i
  have L := (dist_le_pi_dist (gridPoints w K m) (Y ω) i).trans_lt (Metric.mem_ball.mp o)
  have Z : ((i.val:ℝ)/K).toNNReal = i.val/(K:ℝ≥0) := by
    ext;rw [Real.coe_toNNReal _ (by positivity)];simp
  rw [Real.dist_eq] at L
  rw [sample,Z]
  exact L

end KiwiLean.S0009
