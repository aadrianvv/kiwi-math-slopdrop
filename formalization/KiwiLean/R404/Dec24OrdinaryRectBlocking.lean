import KiwiLean.R404.Dec23StripCircuitCore
import KiwiLean.R404.Dec23ReflectedCircuits
import KiwiLean.R404.TriangularShortcutUniformCap
/-! Blocking from the ordinary near-critical rectangle estimate, Nolin
(2008), §3.2, (3.4), with k=803. We require this elementary external
RSW lower bound only on n≤L(p), not on scales above L(p). Actual
closed surrounding circuits on all fixed physical scales are then
constructed with the finite strip gluing previously verified in Lean. -/
noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms
open Set Filter MeasureTheory RectPivotal
open scoped ENNReal Topology

theorem blocking_from_strips (p:ℝ→Set.Icc (0:ℝ) 1) {d q:ℝ} (dp:0<d)(qp:0<q)
    (rsw:∀ᶠ R:ℝ in atTop, ∀ n:ℕ,1≤n→(n:ℝ)≤d*R →
      q≤(siteLaw (unitInterval.symm (p R))).real (horizontalRect 0 0 (803*n) n)) :
    ∃ b:ℝ,0<b ∧ b≤1 ∧ ∀ a∈Ioc (0:ℝ) 1,∀ᶠ R:ℝ in atTop, ∀ c:Site,
      b≤(siteLaw (p R)).real (closedShortcutCircuit c (4*wideIntervalStep R a)) := by
  let j:=max 20 ⌈4/d⌉₊
  let b:ℝ:=(q^(2*j+1))^4
  have bpos:0<b:=by dsimp [b];positivity
  refine ⟨min b 1,lt_min bpos one_pos,min_le_right _ _,?_⟩
  intro a ha
  have big:∀ᶠ R:ℝ in atTop,160≤R*a:=by
    filter_upwards [eventually_ge_atTop (160/a)] with R h;exact (div_le_iff₀ ha.1).mp h
  filter_upwards [rsw,big,eventually_ge_atTop (2/d)] with R strip large len c
  have largeD:2≤d*R:=by have z:=(div_le_iff₀ dp).mp len;linarith only [z]
  have rp:0<R:=(div_pos (by norm_num) dp).trans_le len
  let m:=⌊d*R⌋₊
  have m1:1≤m:=(Nat.le_floor_iff (mul_pos dp rp).le).mpr (by norm_num;linarith only [largeD])
  have mh:(m:ℝ)≤d*R:=Nat.floor_le (mul_pos dp rp).le
  have ml:d*R/2≤(m:ℝ):=by have h:=Nat.lt_floor_add_one (d*R);linarith only [h,largeD]
  have window:StripWindow (unitInterval.symm (p R)) q m := ⟨qp,fun n h h'=>strip n h ((Nat.cast_le.mpr h').trans mh)⟩
  have hi:j≥20:=le_max_left _ _
  have jD:4≤(j:ℝ)*d:=(div_le_iff₀ dp).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _)))
  let t:=4*wideIntervalStep R a
  have s5:5≤wideIntervalStep R a:=(Nat.le_floor_iff (by nlinarith only [large] : 0≤R*a/32)).mpr (by norm_num;linarith only [large])
  have tl:20≤t:=by dsimp [t];omega
  have upper:(t:ℝ)≤R:=by
    have H:(wideIntervalStep R a:ℝ)≤R*a/32:=Nat.floor_le (by nlinarith only [large])
    have A:=mul_le_mul_of_nonneg_left ha.2 rp.le
    dsimp [t];push_cast;linarith only [H,A,rp]
  have range:2*t≤j*m:=by
    have H:=mul_le_mul_of_nonneg_right jD rp.le
    have M:=mul_le_mul_of_nonneg_left ml (Nat.cast_nonneg j)
    exact_mod_cast (show 2*(t:ℝ)≤(j:ℝ)*(m:ℝ) by nlinarith only [H,M,upper])
  rw [RectPivotal.measureReal_closedCircuit]
  exact (min_le_left _ _).trans (window.open_circuit m1 c tl hi range)
#print axioms blocking_from_strips
end KiwiLean.R404.Triangular.OrdinaryArms
