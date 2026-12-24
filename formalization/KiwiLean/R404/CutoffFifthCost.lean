import KiwiLean.R404.CutoffFifth

/-! # The activated fifth channel disappears as the disk shrinks -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff
open Set MeasureTheory Filter GPSMarks GPSLocal ArmMenger Real
open scoped ENNReal Topology Classical

def pairMeasure (R : ℝ) := (siteLaw half).prod (siteLaw (fire R))
instance (R : ℝ) : IsProbabilityMeasure (pairMeasure R) := by unfold pairMeasure;infer_instance

theorem floor_pair {a γ : ℝ} (ap : 0 < a) (gp : 0 < γ) (tiny : γ < a/2) :
    ∀ᶠ R : ℝ in atTop, 1 ≤ ⌊γ*R⌋₊ ∧ ⌊γ*R⌋₊+1 < ⌊a*R⌋₊ ∧
      a/2*R ≤ (↑⌊a*R⌋₊:ℝ) := by
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (1/γ),
    eventually_ge_atTop (4/a)] with R rp low high
  have large : 4 ≤ a*R := by rw [mul_comm];exact (div_le_iff₀ ap).mp high
  have left : 1 ≤ γ*R := by rw [mul_comm];exact (div_le_iff₀ gp).mp low
  have step := mul_lt_mul_of_pos_right tiny rp
  have down := Nat.floor_le (by positivity : 0 ≤ γ*R)
  have up := Nat.lt_floor_add_one (a*R)
  refine ⟨Nat.le_floor (by simpa using left),?_,by linarith only [large,up]⟩
  exact_mod_cast (show (↑⌊γ*R⌋₊:ℝ)+1 < ↑⌊a*R⌋₊ by linarith only [large,step,down,up])

theorem fifth_cost {K L : ℝ} (k1 : 1 ≤ K) (l1 : 1 ≤ L)
    (fr : FrozenOrder K) (fv : FiveOrder L)
    {a γ C : ℝ} (ap : 0 < a) (gp : 0 < γ) (tiny : γ < a/2) (cp : 0 < C) :
    ∀ᶠ R : ℝ in atTop, ∀ F : Finset Site, (F.card:ℝ) ≤ C*R^2 →
      (pairMeasure R).real (extras F ⌊γ*R⌋₊ ⌊a*R⌋₊) ≤
        (16*C*K*L/(a/2)^2)*γ^(3/4:ℝ) := by
  filter_upwards [floor_pair ap gp tiny,fire_bound,eventually_gt_atTop (0:ℝ)] with R size fb rp
  intro F count
  have kp := zero_lt_one.trans_le k1
  have lp := zero_lt_one.trans_le l1
  have non : 0 ≤ (fire R:ℝ) := (fire R).property.1
  apply (extras_bound k1 l1 fr fv size.1 (Nat.lt_of_succ_lt size.2.1) F (fire R)).trans
  calc
    _ ≤ C*R^2 * (4*K*L*(γ*R)^(3/4:ℝ)/(a/2*R)^2 * (4/R^(3/4:ℝ))) := by
      gcongr
      · exact Nat.floor_le (by positivity)
      · exact size.2.2
    _ = _ := by
      rw [mul_rpow gp.le rp.le]
      field_simp
      ring

theorem fifth_rare {d : ℝ} (dp : 0 < d)
    (order : Clock.PowerOrder (fun R => Clock.weight (Clock.diskExit R)) d)
    {a C : ℝ} (ap : 0 < a) (cp : 0 < C) {δ : ℝ} (pos : 0 < δ) :
    ∀ᶠ γ in 𝓝[>] (0:ℝ), ∀ᶠ R : ℝ in atTop, ∀ F : Finset Site,
      (F.card:ℝ) ≤ C*R^2 → (pairMeasure R).real (extras F ⌊γ*R⌋₊ ⌊a*R⌋₊) ≤ δ := by
  obtain ⟨K,k1,fr⟩ := frozen_order dp order
  obtain ⟨L,l1,fv⟩ := Five.five_price dp order
  let D := 16*C*K*L/(a/2)^2
  have small : Tendsto (fun γ : ℝ => D*γ^(3/4:ℝ)) (𝓝[>]0) (𝓝 0) := by
    have cont : ContinuousAt (fun γ : ℝ => D*γ^(3/4:ℝ)) 0 := by fun_prop (disch:=norm_num)
    simpa [Real.zero_rpow (by norm_num : (3/4:ℝ)≠0)] using
      cont.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  filter_upwards [self_mem_nhdsWithin,small.eventually_lt_const pos,
    (eventually_lt_nhds (show (0:ℝ) < a/2 by positivity)).filter_mono nhdsWithin_le_nhds]
    with γ gp tiny size
  have p := fifth_cost k1 l1 fr (fv 0) ap gp size cp
  exact p.mono fun _ ok F h => (ok F h).trans tiny.le

#print axioms fifth_rare
end KiwiLean.R404.Triangular.GPSPlane.Cutoff
