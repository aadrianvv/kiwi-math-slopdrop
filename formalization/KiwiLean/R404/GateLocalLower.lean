import KiwiLean.R404.GateLocalClear
import KiwiLean.R404.Dec23WindowScaleFromCritical

/-! The centred, prescribed-gate four-arm lower bound in a small
physical window. Use the same routing construction as at criticality
with the actual two-colour strip prices at the new parameter. -/

noncomputable section
namespace KiwiLean.R404.Triangular.Nolin.Gates
open Set MeasureTheory Filter Clock RectPivotal Pivotal ArmMenger KiwiLean.R398.Arm
open scoped Classical

variable {D : ℝ → Set Site} {B d M H : ℝ}

theorem local_spaced (disks : PhysicalArm.DiskMasks D B) (papers : CriticalPaperLimits D)
    (dp : 0 < d) (sharp : Clock.Sharp (fun R => Clock.weight (Clock.diskExit R)) d)
    (env : CriticalEnvelope M H) :
    ∃ C : ℕ, 2048 ≤ C ∧ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ R : ℕ in atTop,
      ∀ p : Icc (0:ℝ) 1, (p:ℝ) < 1/2 → (1/2-(p:ℝ)) * (R:ℝ)^(3/4:ℝ) ≤ b →
      a ≤ (siteLaw p).real (spaced R (R/C)) * (R:ℝ)^(5/4:ℝ) := by
  obtain ⟨n,np,a,b,ap,bp,law⟩ := local_clear disks papers dp sharp env
  obtain ⟨T,fromT⟩ := eventually_atTop.mp law
  refine ⟨8*(4*n),by omega,a,b,ap,bp,?_⟩
  filter_upwards [eventually_ge_atTop (8*T+64*n)] with R big p pc dose
  let r := R/8
  let m := r/(4*n)
  have rp : 4 ≤ r := by dsimp [r]; omega
  have inner : 6*r ≤ R := by dsimp [r]; omega
  have outer : R ≤ 10*r := by dsimp [r]; omega
  have dn : 0 < 4*n := by omega
  have mp : 0 < m := Nat.div_pos (by dsimp [r]; omega) dn
  have bound : 4*(n*m) ≤ r := by rw [← mul_assoc]; exact Nat.mul_div_le r (4*n)
  have nle := Nat.le_mul_of_pos_right n mp
  have np' : 1 ≤ n := by omega
  have mle := Nat.le_mul_of_pos_left m np'
  have mul : (3*m+1)*n ≤ r := by
    rw [add_mul,one_mul,mul_assoc,mul_comm m n]
    omega
  have size : 2*R ≤ 160*n*m := by
    have up : r < 4*n*(m+1) := by
      rw [mul_add,mul_one]
      have := Nat.mod_add_div r (4*n)
      have := Nat.mod_lt r dn
      dsimp [m]; omega
    rw [mul_add,mul_one,mul_assoc] at up
    rw [mul_assoc]
    omega
  have grow (e : ℝ) (ep : 0 ≤ e) : (r:ℝ)^e ≤ (R:ℝ)^e :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (show r ≤ R by omega)) ep
  have close := (mul_le_mul_of_nonneg_left (grow (3/4) (by norm_num)) (sub_nonneg.mpr pc.le)).trans dose
  have lower := fromT r (by dsimp [r]; omega) (3*m+1) (by omega) mul p pc close (cutGrid R m n)
    (cutGrid_card ..) (fun _ hx => inner.trans (cutGrid_far hx))
  rw [← Nat.div_div_eq_div_mul]
  have sub := (clear_separates rp inner outer mp np' (by omega) size).trans
    (separated_spaced (by omega))
  exact lower.trans (mul_le_mul (measureReal_mono sub) (grow (5/4) (by norm_num))
    (by positivity) measureReal_nonneg)

theorem local_windows (disks : PhysicalArm.DiskMasks D B) (papers : CriticalPaperLimits D)
    (env : CriticalEnvelope M H) :
    ∃ e q : ℝ, 0 < e ∧ 0 < q ∧ ∀ W h : ℕ, 1 ≤ W → 804*h ≤ W →
      ∀ p : Icc (0:ℝ) 1, (p:ℝ) < 1/2 → (1/2-(p:ℝ)) * (W:ℝ)^(3/4:ℝ) ≤ e →
        StripWindow p q h ∧ StripWindow (unitInterval.symm p) q h := by
  obtain ⟨q,qp,strips⟩ := record_critical_strip_windows
  obtain ⟨b,K,L,bp,K1,_L1,ready⟩ := rect_and_annulus disks papers env
  have cp := rectRussoConstant_pos (zero_lt_one.trans_le K1)
  refine ⟨min b (q/2/rectRussoConstant K),q/2,lt_min bp (by positivity),by positivity,?_⟩
  intro W h wp short p pc dose
  constructor
  · apply record_stripWindow_of_russo K1 strips (by omega : 803*h ≤ 4*W)
    · rw [abs_of_neg (sub_neg.mpr pc),neg_sub,mul_right_comm]
      have sc := Real.rpow_le_rpow (by positivity : 0 ≤ 804*(h:ℝ))
        (by exact_mod_cast short : 804*(h:ℝ) ≤ (W:ℝ)) (by norm_num : (0:ℝ)≤3/4)
      exact (le_div_iff₀ cp).mp ((mul_le_mul_of_nonneg_left sc (sub_nonneg.mpr pc.le)).trans
        (dose.trans (min_le_right _ _)))
    intro u hu
    rw [min_eq_left pc.le,max_eq_right pc.le] at hu
    exact (ready W wp p pc (dose.trans (min_le_left _ _)) u hu).1
  refine ⟨by positivity,?_⟩
  intro n np nh
  have comp : critical ≤ unitInterval.symm p := by
    change 1/2 ≤ 1 - (p:ℝ)
    linarith
  exact ((half_le_self qp.le).trans ((strips h).lower n np nh)).trans
    (siteLaw_real_mono_of_increasing comp
      ((local_horizontalRect ..).measurableSet (axisRectangle_finite ..))
      (upper_increasing (upper_horizontalRect ..)))

theorem local_lower (disks : PhysicalArm.DiskMasks D B) (papers : CriticalPaperLimits D)
    (dp : 0 < d) (sharp : Clock.Sharp (fun R => Clock.weight (Clock.diskExit R)) d)
    (env : CriticalEnvelope M H) : LocalLower := by
  obtain ⟨C,Cp,a,b,ap,bp,law⟩ := local_spaced disks papers dp sharp env
  obtain ⟨J,N,cj,route⟩ := square_routing C (by omega)
  obtain ⟨e,q,ep,qp,windows⟩ := local_windows disks papers env
  obtain ⟨k,kp,cost⟩ := strip_route_price qp N
  obtain ⟨T,fromT⟩ := eventually_atTop.mp (law.and route)
  have jp : 0 < J := by omega
  let f := 2 * (644*(J:ℝ))^4
  have fp : 0 < f := by unfold f; positivity
  refine ⟨a*k/f,min b e,div_pos (mul_pos ap kp) fp,lt_min bp ep,?_⟩
  filter_upwards [eventually_ge_atTop (4*T+12*J)] with W size p pc dose
  let R := W/4
  have big : 3*J ≤ R := by dsimp [R]; omega
  have wp : 1 ≤ W := by omega
  have hw : R ≤ W := by dsimp [R]; omega
  have hp : 3 ≤ R/J := (Nat.le_div_iff_mul_le jp).mpr big
  have fit : 804*(R/J) ≤ W := (Nat.mul_le_mul_right _ (by omega : 804 ≤ J)).trans
    ((Nat.mul_div_le R J).trans hw)
  obtain ⟨white,dark⟩ := windows W (R/J) wp fit p pc (dose.trans (min_le_right _ _))
  obtain ⟨high,plan⟩ := fromT R (by dsimp [R]; omega)
  have grow (v : ℝ) (vp : 0 ≤ v) : (R:ℝ)^v ≤ (W:ℝ)^v :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hw) vp
  have low := high p pc ((mul_le_mul_of_nonneg_left (grow _ (by norm_num))
    (sub_nonneg.mpr pc.le)).trans (dose.trans (min_le_left _ _)))
  have pay := selection p jp big (by dsimp [R]; omega : 4*R ≤ W) (by dsimp [R]; omega)
    kp (fun P => cost p wp hw hp white dark P) plan
  rw [div_le_iff₀ fp]
  calc
    _ ≤ (siteLaw p).real (spaced R (R/C)) * (R:ℝ)^(5/4:ℝ) * k :=
      mul_le_mul_of_nonneg_right low kp.le
    _ = (siteLaw p).real (spaced R (R/C)) * k * (R:ℝ)^(5/4:ℝ) := mul_right_comm ..
    _ ≤ f * mass p W * (W:ℝ)^(5/4:ℝ) :=
      mul_le_mul pay (grow _ (by norm_num)) (by positivity) (mul_nonneg fp.le measureReal_nonneg)
    _ = _ := by ring

#print axioms local_windows
#print axioms local_lower
end KiwiLean.R404.Triangular.Nolin.Gates
