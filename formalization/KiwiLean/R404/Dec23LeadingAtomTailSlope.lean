import KiwiLean.R404.Dec23FinitePhysicalTail
import KiwiLean.R404.GridDifferences

/-! Discrete one-sided density interpolation, with constant 2 and no
increasing/decreasing assumption on the masses. A summable nonnegative
tail and its literal first-difference bound suffice to suppress each atom. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Finset Real MeasureTheory
open scoped ENNReal Topology

theorem finite_mass_slope_square (p:Icc (0:ℝ) 1) (n:ℕ) {D:ℝ}
    (bounds:∀k:ℕ,n≤k→|diff 1 (fullVolumeMass p) k|≤D):
    (fullVolumeMass p n)^2≤2*D*finiteClusterVolumeTail p n:=by
  let q:=fullVolumeMass p
  have one (k:ℕ) (nk:n≤k):q k^2≤2*D*q k+q (k+1)^2:=by
    have d:|q (k+1)-q k|≤D:=bounds k nk
    have up:q k-q (k+1)≤D:=(le_abs_self _).trans ((abs_sub_comm (q k) (q (k+1))) ▸ d)
    have non:0≤q k:=measureReal_nonneg
    nlinarith only [sq_nonneg (q (k+1)-q k),mul_nonneg non (sub_nonneg.mpr up)]
  have sum (s:ℕ):q n^2≤2*D*(∑i∈range s,q (n+i))+q (n+s)^2:=by
    induction s with
    | zero=>simp
    | succ s ih=>
      rw [sum_range_succ,Nat.add_succ]
      nlinarith only [ih,one (n+s) (Nat.le_add_right n s)]
  have raw:=hasSum_finiteClusterVolumeTail p n
  have tail:Tendsto (fun s:ℕ=>(q (n+s))^2) atTop (𝓝 0):=by
    simpa only [zero_pow (by decide:(2:ℕ)≠0)] using raw.summable.tendsto_atTop_zero.pow 2
  have limit:Tendsto (fun s:ℕ=>2*D*(∑i∈range s,q (n+i))+q (n+s)^2) atTop (𝓝 (2*D*finiteClusterVolumeTail p n)):=by
    simpa only [add_zero] using (raw.tendsto_sum_nat.const_mul (2*D)).add tail
  exact le_of_tendsto_of_tendsto tendsto_const_nhds limit (Eventually.of_forall sum)

#print axioms finite_mass_slope_square
end KiwiLean.R404.Triangular.RecordCross
end
