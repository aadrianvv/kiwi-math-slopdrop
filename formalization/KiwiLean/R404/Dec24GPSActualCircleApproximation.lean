import KiwiLean.R404.Dec24GPSOneArmCollar

/-! One-sided replacement of the *actual* microscopic GPS particle by
one wired rounded region, at relative error o(1), uniformly with moving
observation sites and nonlattice circle centres. This controls first
moments without requiring the cluster indicators to agree identically. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory KiwiLean.R398.Arm
open scoped ENNReal Topology

private theorem recentred (z q : Site) (r : ℝ) :
    (fun s : Site=>z+s) ⁻¹' gpsCenterDisk (center q) r = gpsCenterDisk (center (q-z)) r := by
  ext s
  change dist (center (z+s)) (center q)≤r ↔ dist (center s) (center (q-z))≤r
  rw [gps_center_distance,gps_center_distance,show z+s-q=s-(q-z) by abel]

private theorem true_round_sandwich {o : ℂ} {r : ℝ} {q z : Site} (large : 32≤r)
    (round : dist (center q) o ≤ 1) (near : dist (center z) o ≤ r/4) :
    ( {ω : Config | z∈wired (gpsCenterDisk (center q) (r+3)) ω} ⊆
      {ω | occupiedCircleGate o r ω z}) ∧
    ({ω | occupiedCircleGate o r ω z} ⊆
      {ω : Config | z∈wired (gpsCenterDisk (center q) (r-3)) ω}) := by
  have e : gpsCenterDisk o (r+2) ⊆ gpsCenterDisk (center q) (r+3) := by
    intro x h
    change dist (center x) o ≤r+2 at h
    change dist (center x) (center q)≤r+3
    have d := dist_triangle (center x) o (center q)
    rw [dist_comm o (center q)] at d
    linarith only [d,h,round]
  have f : gpsCenterDisk (center q) (r-3) ⊆ gpsCenterDisk o (r-2) := by
    intro x h
    change dist (center x) (center q) ≤r-3 at h
    change dist (center x) o≤r-2
    linarith only [dist_triangle (center x) (center q) o,h,round]
  exact ⟨fun ω h=>(actual_gate_wired_sandwich o r ω (near.trans (by linarith only [large]))).1 (wire_antitone_sites e ω h),
    fun ω h=>wire_antitone_sites f ω ((actual_gate_wired_sandwich o r ω (near.trans (by linarith only [large]))).2 h)⟩

private theorem site_inside {o : ℂ} {r : ℝ} {q z : Site} (large : 32≤r)
    (round : dist (center q) o ≤1) (near : dist (center z) o ≤r/4) :
    dist (center z) (center q) ≤ r/3 := by
  have t:=dist_triangle (center z) o (center q)
  rw [dist_comm o (center q)] at t
  linarith only [t,large,round,near]

theorem actual_circle_rim_mismatch {c η : ℝ} (cp : 0<c) (ep : 0<η) (sup : UniformPrefactor c η)
    (r : ℕ→ℝ) (o : ℕ→ℂ) (q z : ℕ→Site) (grow : Tendsto r atTop atTop)
    (large : ∀j,32≤r j) (round : ∀j,dist (center (q j)) (o j)≤1)
    (central : ∀j,dist (center (z j)) (o j)≤r j/4) :
    let U:=fun j=>gpsCenterDisk (center (q j)) (r j-3)
    let V:=fun j=>gpsCenterDisk (center (q j)) (r j+3)
    Tendsto (fun j => (siteLaw critical).real
      ({ω | occupiedCircleGate (o j) (r j) ω (z j)} \ {ω | z j ∈ wired (V j) ω}) /
      (siteLaw critical).real {ω | z j ∈ wired (U j) ω}) atTop (𝓝 0) := by
  let U:=fun j=>gpsCenterDisk (center (q j)) (r j-3)
  let V:=fun j=>gpsCenterDisk (center (q j)) (r j+3)
  let I:=fun j=>{ω : Config | z j ∈ wired (U j) ω}
  let O:=fun j=>{ω : Config | z j ∈ wired (V j) ω}
  let A:=fun j=>{ω : Config | occupiedCircleGate (o j) (r j) ω (z j)}
  let μ:=siteLaw critical
  change Tendsto (fun j=>μ.real (A j \ O j)/μ.real (I j)) atTop (𝓝 0)
  have d j:=site_inside (large j) (round j) (central j)
  have zU (j) : z j∈U j := by change dist _ _ ≤ r j-3;linarith only [d j,large j]
  have zV (j) : z j∈V j := by change dist _ _ ≤ r j+3;linarith only [d j,large j]
  have hc j : ‖center (q j-z j)‖≤r j/3 := by
    rw [center_norm,←gps_center_distance,dist_comm]
    exact d j
  have shell := actual_wired_shells_same_price cp ep sup r (fun j=>q j-z j) grow large hc
  have pU j : μ.real (I j) = armProb (gpsCenterDisk (center (q j-z j)) (r j-3)) :=
    (anchored_wired_price (zU j)).trans (congrArg armProb (recentred (z j) (q j) (r j-3)))
  have pV j : μ.real (O j) = armProb (gpsCenterDisk (center (q j-z j)) (r j+3)) :=
    (anchored_wired_price (zV j)).trans (congrArg armProb (recentred (z j) (q j) (r j+3)))
  have dU (j) : Domain (gpsCenterDisk (center (q j-z j)) (r j-3)) := by
    apply lattice_circle_is_domain (by linarith only [large j])
    rw [←recentred (z j) (q j)]
    change z j+0 ∈ U j
    simpa only [add_zero] using zU j
  have pos j : 0<μ.real (I j) := by rw [pU];exact arm_pos (dU j)
  have b j := true_round_sandwich (large j) (round j) (central j)
  have mO (j) : MeasurableSet (O j) := by
    let D: Set Site := (fun s : Site=>z j+s) ⁻¹' V j
    have h0:0∈D:=by change z j+0∈V j;simpa only [add_zero] using zV j
    have e : O j = shiftConfig (z j) ⁻¹' {ν| BoundaryArm D ν} := by
      ext w
      exact (wired_recenter_sample (V j) (z j) w).trans (boundary_iff_wired h0).symm
    rw [e]
    exact (boundary_measurable D).preimage (measurePreserving_shiftConfig critical _).measurable
  have R : Tendsto (fun j=>μ.real (O j)/μ.real (I j)) atTop (𝓝 1) := shell.congr (by intro j;rw [pU,pV])
  have upper : Tendsto (fun j => 1-μ.real (O j)/μ.real (I j)) atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x:=(1:ℝ))).sub R
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds upper
  · intro j
    exact div_nonneg measureReal_nonneg (pos j).le
  · intro j
    have cmp:= measureReal_mono (μ:=μ) (sdiff_subset_sdiff_left (t:=O j) (b j).2) (measure_ne_top _ _)
    rw [measureReal_sdiff ((b j).1.trans (b j).2) (mO j)] at cmp
    apply (div_le_iff₀ (pos j)).mpr
    rwa [sub_mul,one_mul,div_mul_cancel₀ _ (pos j).ne']

#print axioms actual_circle_rim_mismatch
end KiwiLean.R404.Triangular.RecordCross
end
