import KiwiLean.R404.Dec23GoodRecordsFromDisk
import KiwiLean.R404.Dec23MovingRadiusArms
import KiwiLean.R404.Dec23RecordAreas

/-! Disjoint positive-mass exterior records with a sharp one-arm prefactor persist
at every bias in a genuine moving central window. This uses exactly the size of the
observation cylinders, not the area of the whole length-k shield. There is no k
in the condition on the bias. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set MeasureTheory Filter Real KiwiLean.R398.Arm
open scoped ENNReal Classical Topology BigOperators

def MovingGoodRecordEstimate : Prop :=
  ∃ e c t B : ℝ, 0<e ∧ 0<c ∧ 0<t ∧ t≤1 ∧ 0<B ∧
  ∃ L:ℕ, 2000≤L ∧ ∀ (k l:ℕ) (hk:0<k) (hl:L≤l) (p:Icc (0:ℝ) 1),
    sizeObservationScale (observationArea l)*|2*(p:ℝ)-1|≤e →
    ∀ hpos:0<l,
    let hConf := shieldConfinement_of_rectangle_intersection (k:=k) recordRectangleCrossingsIntersect hpos
    let R := canonicalShieldPartition p hk hpos hConf
    ∃ I : Finset (CanonicalShieldCode hk hpos hConf),
      c*t^k*(l:ℝ)^(-armExponent) ≤ ∑ i ∈ I,(siteLaw p).real (R.record i) ∧
      ∀ i∈I, siteLaw p (R.record i)≠0 ∧ R.recordMomentScore ((l:ℝ)^volumeExponent) i≤B*k

theorem moving_good_records_from_disk {c:ℝ} (hc:0<c)
    (lim:Tendsto (fun r:ℝ => r^armExponent*diskProb r) atTop (𝓝 c)) : MovingGoodRecordEstimate := by
  obtain ⟨e,b,K,ep,bp,Kp,L,arms⟩:=moving_radius_arms_from_disk hc lim
  obtain ⟨q,qp,closed,bridges⟩:=critical_record_crossings
  obtain ⟨d,dp,circuits⟩:=critical_record_rings
  let v:=min (min q d) 1
  have vp:0<v:=lt_min (lt_min qp dp) zero_lt_one
  have v1:v≤1:=min_le_right _ _
  have vq:v≤q:=(min_le_left _ _).trans (min_le_left _ _)
  have vd:v≤d:=(min_le_left _ _).trans (min_le_right _ _)
  let u:=v/2
  have up:0<u:=half_pos vp
  have u1:u≤1:=by dsimp only [u];linarith
  obtain ⟨f,fp,good⟩:=stable_rare_cylinders (H:=0) vp (by norm_num)
  obtain ⟨F,stable⟩:=eventually_atTop.mp good
  let a:=b*(2:ℝ)^(-armExponent)
  have ap:0<a:=mul_pos bp (Real.rpow_pos_of_pos (by norm_num) _)
  let B:=reservoirMomentBudgetConstant (u^3) (a*u^3) K 368
  have Bp:0<B:=reservoirMomentBudgetConstant_pos (pow_pos up _) (mul_pos ap (pow_pos up _)) Kp.le 368
  refine ⟨min e f,a*u^3/2,(u^3)^40,2*B,lt_min ep fp,by positivity,by positivity,
    pow_le_one₀ (pow_nonneg up.le _) (pow_le_one₀ up.le u1),by positivity,
    max 2000 (max L F),le_max_left _ _,?_⟩
  intro k l hk hl p small hpos
  have old:2000≤l:=(le_max_left _ _).trans hl
  have Ll:L≤l:=(le_max_left _ _).trans ((le_max_right _ _).trans hl)
  have Fl:F≤l:=(le_max_right _ _).trans ((le_max_right _ _).trans hl)
  have bound:=arms l Ll p (small.trans (min_le_left _ _))
  have lift (T:SupportedColorTest) (area:T.sites.card≤observationArea l)
      (base:v≤(siteLaw critical).real T.event):u≤(siteLaw p).real T.event:=by
    have FN:=Fl.trans ((by omega:l≤3*l).trans (three_le_area l))
    have low:v*(observationArea l:ℝ)^(-(0:ℝ))≤(siteLaw critical).real T.event:=by simpa using base
    exact (div_le_div_of_nonneg_right base (by norm_num : (0:ℝ)≤2)).trans
      ((stable _ FN _ _ T.reads area low p (small.trans (min_le_right _ _))).1)
  have h2:0<2*l:=by omega
  have lo:a*(l:ℝ)^(-armExponent)≤(siteLaw p).real (fullPlaneArm 0 (2*l)):=by
    calc _ = b*((2*(l:ℝ))^(-armExponent)) := by
            rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (Nat.cast_nonneg l)];dsimp only [a];ring
         _ ≤ _ := by simpa only [Nat.cast_mul,Nat.cast_ofNat] using (bound (2*l) h2 (by omega) 0).1
  have upper (r:ℕ) (hr:0<r) (rl:r≤l):
      (siteLaw p).real {ω | (r:ℝ≥0∞)≤clusterRadius ω}≤K*(r:ℝ)^(-armExponent):=by
    rw [←origin_fullPlaneArm_eq_radius hr]
    exact (bound r hr (by omega) 0).2
  obtain ⟨rt,op⟩:=bridges l (by omega)
  let hConf := shieldConfinement_of_rectangle_intersection (k:=k) recordRectangleCrossingsIntersect hpos
  obtain ⟨I,mass,budget⟩:=canonicalShield_good_record_mass_of_ordinary_inputs p hk old hConf up u1 ap Kp.le
    (fun j=>lift _ (ring_card l _) (vd.trans (circuits (shieldCenter l j) l (by omega))))
    (fun i hi=>lift _ (bridge_card l i hi) (vq.trans (op i hi))) (lift _ (root_card l) (vq.trans rt))
    (fun j _=>lift _ (closed_card k l j) (vq.trans (closed k l hpos j))) lo upper
  exact ⟨I,by convert mass using 1 <;> ring,
    fun i hi => ⟨(budget i hi).1,by simpa only [B,mul_assoc] using (budget i hi).2⟩⟩

#print axioms moving_good_records_from_disk
end KiwiLean.R404.Triangular.RecordCross
end
