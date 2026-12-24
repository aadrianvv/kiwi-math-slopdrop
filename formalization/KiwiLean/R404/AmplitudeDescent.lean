import KiwiLean.R404.PivotalDiskOrder

/-! # Propagation of an arbitrary lower angular barrier

A nonnegative linear combination of the lower barrier and the
negative of the upper barrier is again a submartingale. This allows
a fixed angular tolerance on a starting window of arbitrary radius. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle.Amplitude
open Real MeasureTheory Set Filter KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Topology

def Claim (δ A B : ℝ) (Q : Quad) : Prop :=
  A * barrier δ (-1) Q ≤ price Q + B * barrier δ 1 Q

def Window (N : ℝ) (Q : Quad) : Prop :=
  MarkedQuad Q ∧ N ≤ radius Q.sites ∧ radius Q.sites < 2*N

theorem descend {Q : Quad} {S : Scan Q} {ε C : ℝ} (P : Parallel S ε C)
    {A : ℝ} {D : Calibration A} {δ K L a b : ℝ}
    (ready : Ready Q D δ L ε K C) (m : maximal Q.offsets) (wide : Wide L Q.offsets)
    (ap : 0 ≤ a) (bp : 0 ≤ b) (smaller : ∀ ω, Claim δ a b (S.final ω)) :
    Claim δ a b Q := by
  have hit := P.integrable price
  have high := (P.integrable (barrier δ 1)).const_mul b
  have step := setIntegral_mono_on ((P.integrable (barrier δ (-1))).const_mul a)
    (hit.add high) P.test.1 (fun ω _ => smaller ω)
  simp only [Pi.add_apply] at step
  rw [integral_add hit.integrable high,integral_const_mul,integral_const_mul] at step
  have mart := pivot_martingale S (P.fresh Q.sites) P.test.1
  obtain ⟨u,l⟩ := P.barriers ready m wide
  have one : P.block.mass = 1 := by simp [Block.mass,Parallel.block]
  rw [one,one_mul] at mart u l
  exact ((mul_le_mul_of_nonneg_left l ap).trans step).trans
    (add_le_add mart.le (mul_le_mul_of_nonneg_left u bp))

theorem propagate (charts : DomainCharts) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ᶠ N : ℝ in atTop, ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b →
      (∀ Q, Window N Q → Claim δ a b Q) →
      ∀ Q : Quad, MarkedQuad Q → N ≤ radius Q.sites → Claim δ a b Q := by
  obtain ⟨q,qp,window⟩ := accuracy_window charts markedCardy
  obtain ⟨D⟩ := Calibration.exists_calibration (by norm_num : (3072:ℝ) ≤ 3072)
  let r := min q (holder/2)
  let δ := min (r/4) 1
  have rp : 0 < r := lt_min qp (half_pos holder_pos)
  have dp : 0 < δ := lt_min (by positivity) zero_lt_one
  have dr : 3*δ < r := by linarith only [rp,show δ ≤ r/4 from min_le_left _ _]
  have d1 : δ ≤ 1 := min_le_right _ _
  have rq : r ≤ q := min_le_left _ _
  have dq : δ ≤ q := by linarith
  have rh : r < holder := (min_le_right _ _).trans_lt (half_lt_self holder_pos)
  obtain ⟨M,ok⟩ := eventually_atTop.mp (window.and
    ((ready_window qp dp dq d1 D).and (eventually_gt_atTop (1:ℝ))))
  refine ⟨δ,dp,d1,?_⟩
  filter_upwards [eventually_start dp dr rh,eventually_ge_atTop M] with N start large
  intro a b ap bp base Q
  induction Q using (measure (fun Q : Quad => Q.sites.ncard)).wf.induction with
  | h Q ih =>
    intro marked big
    obtain ⟨R,m,s,mx⟩ := choose_tip marked
    have swap : Claim δ a b Q ↔ Claim δ a b R := by
      simp only [Claim,barrier,decay,testWeight,correction,s.cost_eq,s.radius_eq,s.amplitude]
    apply swap.mpr
    rw [s.radius_eq] at big
    rcases lt_or_ge (radius R.sites) (2*N) with small|high
    · exact base R ⟨m,big,small⟩
    by_cases pos : 0 < barrier δ (-1) R
    · have wide := separated_mono rq (start.one.trans big) (start.positive_separated m big pos)
      obtain ⟨acc,ready,r1⟩ := ok _ (large.trans big)
      have h := acc R.sites rfl
      have space (i : Fin 3) : 32*mesh (radius R.sites ^ (-q)) ≤ distEnd (R.offsets i) := by
        have low := wide.tip i
        rw [one_div,inv_inv] at low
        linarith only [low,h.fine.thin,h.fine.pos]
      obtain ⟨S,⟨P⟩,final⟩ := physical_scan m r1 h space
      apply descend P (ready R rfl) mx wide ap bp
      intro ω
      apply ih _ _ (final ω) ((show N ≤ radius R.sites / 2 by linarith only [high]).trans
        (child_radius P h.fine m ω (final ω)))
      change (S.final ω).sites.ncard < Q.sites.ncard
      rw [s.number]
      exact ncard_lt_ncard (P.smaller ω) R.domain.1
    have good : 0 ≤ barrier δ 1 R :=
      (rpow_nonneg (radius_pos m).le _).trans (start.floor dp big)
    exact (mul_nonpos_of_nonneg_of_nonpos ap (not_lt.mp pos)).trans
      (add_nonneg measureReal_nonneg (mul_nonneg bp good))

#print axioms propagate
end KiwiLean.R404.Triangular.PivotalAngle.Amplitude
