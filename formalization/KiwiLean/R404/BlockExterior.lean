import KiwiLean.R404.BlockCut
import KiwiLean.R404.BlockGrowth

/-! A positive sum of separated exterior configurations, obtained
by absorbing failures of the cut into a slightly wider sum of pivotal
blocks. The local parameter range is uniform over all ambient sizes. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin.Gates
open Set MeasureTheory Filter KiwiLean.R398.Arm Pivotal RectPivotal ArmMenger
open scoped Classical Topology

def exteriorSum (p : Icc (0:ℝ) 1) (r t d k : ℕ) :=
  ∑ z ∈ zone r d, (siteLaw p).real (exterior (4*r) z (16*t) (t/(4*k)))

private theorem scales {k t : ℕ} (kp : 64 ≤ k) (late : 16*k ≤ t) :
    let m := t/(4*k)
    0 < m ∧ 4 ≤ 3*m+1 ∧ (3*m+1)*k ≤ t ∧ 3*m+1 ≤ t ∧ 2*(16*t) ≤ 160*k*m := by
  let m := t/(4*k)
  have kp' : 0 < 4*k := by omega
  have mp : 4 ≤ m := (Nat.le_div_iff_mul_le kp').mpr (by omega)
  have cap : 4*k*m ≤ t := Nat.mul_div_le t (4*k)
  have near : t < (m+1)*(4*k) := (Nat.div_lt_iff_lt_mul kp').mp (Nat.lt_succ_self m)
  have low := Nat.mul_le_mul_left k mp
  have km := Nat.le_mul_of_pos_left m (by omega : 0 < k)
  change 0 < m ∧ 4 ≤ 3*m+1 ∧ (3*m+1)*k ≤ t ∧ 3*m+1 ≤ t ∧ 2*(16*t) ≤ 160*k*m
  rw [add_mul,one_mul,mul_assoc,mul_comm m,mul_assoc]
  rw [mul_assoc] at cap
  rw [add_mul,one_mul,mul_left_comm,mul_comm m] at near
  omega

theorem block_cut_sum {D : ℝ → Set Site} {B M H : ℝ}
    (disks : PhysicalArm.DiskMasks D B) (papers : CriticalPaperLimits D)
    (env : CriticalEnvelope M H) :
    ∃ k : ℕ, 64 ≤ k ∧ ∃ b : ℝ, 0 < b ∧ ∀ᶠ t : ℕ in atTop, ∀ (r d : ℕ), d+104*t < r →
    ∀ p : Icc (0:ℝ) 1, (p:ℝ) < 1/2 → (1/2-(p:ℝ))*(t:ℝ)^(3/4:ℝ) ≤ b →
    blockSum p r t (d+104*t) ≤ 8*blockSum p r t d →
    blockSum p r t d ≤ 2*exteriorSum p r t d k := by
  obtain ⟨e,J,ep,Jp,enlarge⟩ := zone_enlarge disks papers env
  obtain ⟨K,Kp,ready⟩ := mesh_four disks papers env
  have vanish : Tendsto (fun k : ℕ => 8*J*K * (k:ℝ)^(-(1/8:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply] using!
      (((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/8)).comp
        tendsto_natCast_atTop_atTop).const_mul (8*J*K))
  obtain ⟨k,small,kp⟩ := ((vanish.eventually
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2))).and (eventually_ge_atTop 64)).exists
  obtain ⟨b,bp,mesh⟩ := ready k kp
  refine ⟨k,kp,min b e,lt_min bp ep,?_⟩
  filter_upwards [eventually_ge_atTop (16*k)] with t late r d safe p pc dose control
  let F := K*(k:ℝ)^(-(1/8:ℝ))
  have fp : 0 ≤ F := by unfold F; positivity
  obtain ⟨mp,sp,sn,wide,size⟩ := scales kp late
  have one (z : Site) (hz : z ∈ zone r d) :
      blockMass p r t z ≤ (siteLaw p).real (exterior (4*r) z (16*t) (t/(4*k))) +
        blockMass p r (26*t) z * F := by
    obtain ⟨deep,away⟩ := zone_deep (t:=16*t+3*t) hz (by omega)
    apply (cut_bound (by omega) (by omega : 1 ≤ k) deep away mp wide size p).trans
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
    exact mesh t _ sp sn p pc (dose.trans (min_le_left _ _)) _
      (Finset.card_image_le.trans (cutGrid_card ..))
  have total := Finset.sum_le_sum one
  rw [Finset.sum_add_distrib,← Finset.sum_mul] at total
  change blockSum p r t d ≤ exteriorSum p r t d k + blockSum p r (26*t) d * F at total
  have big := (enlarge r t d (by omega) safe p pc (dose.trans (min_le_right _ _))).trans
    (mul_le_mul_of_nonneg_left control Jp.le)
  have nn : 0 ≤ blockSum p r t d := Finset.sum_nonneg fun _ _ => measureReal_nonneg
  have price : 8*J*F ≤ 1/2 := by unfold F; rw [← mul_assoc]; exact small.le
  linarith only [total,mul_le_mul_of_nonneg_right big fp,mul_le_mul_of_nonneg_right price nn]

theorem exterior_sum_lower {D : ℝ → Set Site} {B M H ε : ℝ}
    (disks : PhysicalArm.DiskMasks D B) (papers : CriticalPaperLimits D)
    (env : CriticalEnvelope M H) (ep : 0 < ε) (eh : ε < 1/2) :
    ∃ k L : ℕ, 1 ≤ k ∧ 1 ≤ L ∧ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ t : ℕ in atTop,
    ∀ r : ℕ, L*t ≤ r → ∀ p : Icc (0:ℝ) 1, (p:ℝ) < 1/2 → NoEarlier ε p (4*r+1) →
    (1/2-(p:ℝ))*(t:ℝ)^(3/4:ℝ) ≤ b →
    ∃ d : ℕ, d+104*t < r ∧ a*(t:ℝ)^2 ≤ exteriorSum p r t d k := by
  obtain ⟨k,kp,b,bp,cut⟩ := block_cut_sum disks papers env
  obtain ⟨a,ap,law⟩ := zone_lower ep eh
  obtain ⟨L,lp,margin⟩ := doubling_margin ap
  refine ⟨k,L,by omega,lp,a/2,b,half_pos ap,bp,?_⟩
  filter_upwards [cut,eventually_gt_atTop 0] with t absorb tp r big p pc guard dose
  have rp := (Nat.mul_pos lp tp).trans_le big
  have start := law p r t rp tp pc.le guard
  obtain ⟨d,td,safe,bound⟩ := margin p r t tp big start
  refine ⟨d,safe,?_⟩
  linarith only [start.trans (zone_mono p r t td),absorb r d safe p pc dose bound]

#print axioms exterior_sum_lower
end KiwiLean.R404.Triangular.Nolin.Gates
