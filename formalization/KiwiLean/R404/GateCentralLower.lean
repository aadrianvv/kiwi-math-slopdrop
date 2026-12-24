import KiwiLean.R404.GateJointAperture
import KiwiLean.R404.GateCriticalLower
import KiwiLean.R404.Dec23GPSProtectedPhysicalArms

/-! The critical centred gate price gives a true central pivotal
probability on a square. Joint pivotality controls its loss under a
small change of bias. Re-extract the four cyclic threads at the new
parameter before imposing landing conditions. -/

noncomputable section
namespace KiwiLean.R404.Triangular.Nolin.Gates
open Set MeasureTheory Filter RectPivotal Pivotal ArmMenger KiwiLean.R398.Arm Clock
open scoped Classical

theorem central_of_cross {n : ℕ} (np : 1 ≤ n) (p : Icc (0:ℝ) 1) :
    mass p n ≤ (siteLaw p).real (central n) := by
  unfold mass
  rw [← (measurePreserving_shiftConfig p (hub n)).measureReal_preimage
    ((cross_reads ..).measurableSet (finite_boxAround 0 _)).nullMeasurableSet]
  apply le_trans _ (landed_probability_le_pivotal p (by omega : 0 < 4*n) (hub n))
  exact measureReal_mono (cross_lands_at np le_rfl (by omega)
    (by dsimp [hub];omega) (by dsimp [hub];omega) (by dsimp [hub];omega) (by dsimp [hub];omega))

theorem central_lower {D : ℝ → Set Site} {B d M H : ℝ}
    (disks : PhysicalArm.DiskMasks D B) (papers : CriticalPaperLimits D)
    (dp : 0 < d) (sharp : Clock.Sharp (fun R => Clock.weight (Clock.diskExit R)) d)
    (env : CriticalEnvelope M H) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ n : ℕ in atTop, ∀ p : Icc (0:ℝ) 1, (p:ℝ)<1/2 →
      (1/2-(p:ℝ))*(n:ℝ)^(3/4:ℝ) ≤ b → a ≤ (siteLaw p).real (central n) * (n:ℝ)^(5/4:ℝ) := by
  obtain ⟨a,ap,law⟩ := critical_lower disks papers dp sharp
  obtain ⟨b,K,L,bp,_K1,L1,ready⟩ := rect_and_annulus disks papers env
  let V := max 1 (jointBudget K L)
  have vp : 0 < V := zero_lt_one.trans_le (le_max_left _ _)
  have half : 0 < a/2 := by positivity
  refine ⟨a/2,min b (a/2/V),half,lt_min bp (div_pos half vp),?_⟩
  filter_upwards [law,eventually_ge_atTop 4] with n low np p pc dose
  have pos : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have pay : (siteLaw critical).real (central n) ≤ (siteLaw p).real (central n) +
      (1/2-(p:ℝ)) * (V * (n:ℝ)^(-(1/2:ℝ))) := by
    apply ordinary_growth_bound (axisRectangle_finite ..) (central_reads n)
      (p:=p) (q:=critical) pc.le
    intro q hq
    obtain ⟨H,outer⟩ := ready n (by omega) p pc (dose.trans (min_le_left _ _)) q hq
    exact (cost_sum np H L1 outer).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have start := low.trans (mul_le_mul_of_nonneg_right (central_of_cross (by omega) critical)
    (Real.rpow_nonneg pos.le _))
  have low' := start.trans (mul_le_mul_of_nonneg_right pay (Real.rpow_nonneg pos.le _))
  have prod : (n:ℝ)^(-(1/2:ℝ)) * (n:ℝ)^(5/4:ℝ) = (n:ℝ)^(3/4:ℝ) := by
    rw [← Real.rpow_add pos]; norm_num
  have small := (le_div_iff₀ vp).mp (dose.trans (min_le_right _ _))
  rw [add_mul,mul_assoc (1/2-(p:ℝ)),mul_assoc V,prod] at low'
  linarith only [low',small]

private theorem central_threads {n : ℕ} (np : 2 ≤ n) {ω : Config} (yes : ω ∈ central n) :
    GPSLocal.physicalArms (hub n) n ω := by
  let D := axisRectangle 0 0 (4*n) (4*n)
  let A := {z : Site | z.1 = 0}
  let T := {z : Site | z.1 = 0 + ((4*n:ℕ):ℤ)}
  have iff (w : Config) : GPSLocal.connects D A T w ↔ w ∈ horizontalRect 0 0 (4*n) (4*n) := by
    constructor
    · rintro ⟨l,hl,r,hr,path⟩
      exact ⟨l,r,hl,hr,path⟩
    rintro ⟨l,r,hl,hr,path⟩
    exact ⟨l,hl,r,hr,path⟩
  apply GPSLocal.physical_pivot np _ _ ((iff _).mpr yes.1) (fun h => yes.2 ((iff _).mp h))
  · intro z hz
    simp only [boxAround,mem_ofPred_eq,latticeDist,siteRadius,Prod.fst_sub,Prod.snd_sub,hub] at hz
    simp only [D,axisRectangle,mem_prod,mem_Icc]
    omega
  apply disjoint_left.mpr
  intro z hz h
  simp only [boxAround,mem_ofPred_eq,latticeDist,siteRadius,Prod.fst_sub,Prod.snd_sub,hub] at hz
  simp only [mem_union,A,T,mem_ofPred_eq] at h
  omega

theorem pivot_to_clock {r : ℕ} (rp : 1 ≤ r) (p : Icc (0:ℝ) 1) :
    (siteLaw p).real (central (80*r)) ≤
      (siteLaw p).real (alternating (diskExit (40*(r:ℝ)))) := by
  rw [← (measurePreserving_shiftConfig p (hub (80*r))).measureReal_preimage
    (measurable_alternating (T:=diskExit (40*(r:ℝ))) (by positivity : 0 ≤ 40*(r:ℝ)) (fun _ hx => hx)).nullMeasurableSet]
  refine measureReal_mono ?_
  intro ω h
  obtain ⟨A,_⟩ := central_threads (by omega) h
  apply alternating_mono (S:={z | latticeDist 0 z = 80*r}) _ (show _ from ⟨A⟩)
  intro z hz
  have high := latticeRadius_le_twice_euclidean z
  simp only [mem_ofPred_eq,latticeDist,sub_zero] at hz
  rw [hz] at high
  push_cast at high
  change 40*(r:ℝ) ≤ euclideanRadius z
  linarith only [high]

theorem local_threads {D : ℝ → Set Site} {B d M H : ℝ}
    (disks : PhysicalArm.DiskMasks D B) (papers : CriticalPaperLimits D)
    (dp : 0 < d) (sharp : Clock.Sharp (fun R => Clock.weight (Clock.diskExit R)) d)
    (env : CriticalEnvelope M H) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ r : ℕ in atTop, ∀ p : Icc (0:ℝ) 1, (p:ℝ)<1/2 →
      (1/2-(p:ℝ))*(r:ℝ)^(3/4:ℝ) ≤ b →
        a ≤ (siteLaw p).real (alternating (diskExit (40*(r:ℝ)))) * (r:ℝ)^(5/4:ℝ) := by
  obtain ⟨a,b,ap,bp,good⟩ := central_lower disks papers dp sharp env
  obtain ⟨T,fromT⟩ := eventually_atTop.mp good
  refine ⟨a/(80:ℝ)^(5/4:ℝ),b/(80:ℝ)^(3/4:ℝ),div_pos ap (by positivity),div_pos bp (by positivity),?_⟩
  filter_upwards [eventually_ge_atTop (T+1)] with r rp p pc small
  have dose : (1/2-(p:ℝ)) * ((80*r:ℕ):ℝ)^(3/4:ℝ) ≤ b := by
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num : (0:ℝ)≤80) (Nat.cast_nonneg _),
      mul_comm ((80:ℝ)^(3/4:ℝ)),← mul_assoc]
    exact (le_div_iff₀ (by positivity)).mp small
  have low := fromT (80*r) (by omega) p pc dose
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num : (0:ℝ)≤80)
    (Nat.cast_nonneg _),mul_comm ((80:ℝ)^(5/4:ℝ)),← mul_assoc] at low
  exact ((div_le_iff₀ (by positivity)).mpr low).trans
    (mul_le_mul_of_nonneg_right (pivot_to_clock (by omega) p) (by positivity))

#print axioms central_lower
#print axioms local_threads
end KiwiLean.R404.Triangular.Nolin.Gates
