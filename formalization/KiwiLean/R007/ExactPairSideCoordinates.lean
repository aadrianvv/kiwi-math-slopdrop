import KiwiLean.R007.ExactObservableMixture
/-! An observable of the two literal independent Durfee sides may correlate
them arbitrarily. This product saddle theorem integrates the full integer
range, not just equally sized or independently tested sides. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.SideCLT
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal Topology

theorem side_atoms_sum (q:Tilt):Summable (fun d:ℕ=>(sideLaw q).real {d}) ∧
    (∑'d:ℕ,(sideLaw q).real {d})=1:=by
  simp only [sideLaw_atom]
  refine ⟨(sideWeight_summable q).div_const _,?_⟩
  rw [tsum_div_const];exact div_self (KiwiLean.R007.normalizer_pos q).ne'

theorem central_observable_pair (F:ℕ→ℕ→ℕ→ℝ) (f:ℝ→ℝ→ℝ)(non:∀n d e,0≤F n d e)
    {K:ℝ}(cap:∀ᶠ n in atTop,∀d e,F n d e≤K)
    (test:∀x y:ℝ,Tendsto (fun n=>F n (indexedSide (temperature n) x)
        (indexedSide (temperature n) y)) atTop (𝓝 (f x y))):
    Tendsto (fun n=>∑'d:ℕ,(sideLaw (originalTilt n)).real {d}*
       ∑'e:ℕ,(sideLaw (originalTilt n)).real {e}*F n d e) atTop
      (𝓝 (∫x:ℝ,sideDensity x*(∫y:ℝ,sideDensity y*f x y))):=by
  let w(n i:ℕ):ℝ:=(sideLaw (originalTilt n)).real {i}
  let H(n d:ℕ):ℝ:=∑'e,w n e*F n d e
  have H0(n d:ℕ):0≤H n d:=tsum_nonneg (fun e=>mul_nonneg measureReal_nonneg (non n d e))
  have HB:∀ᶠn in atTop,∀d,H n d≤K:=by
    filter_upwards [cap] with n hn d
    obtain ⟨S,one⟩:=side_atoms_sum (originalTilt n)
    have Si:Summable (fun e=>w n e*F n d e):=Summable.of_nonneg_of_le
        (fun e=>mul_nonneg measureReal_nonneg (non n d e))
        (fun e=>mul_le_mul_of_nonneg_left (hn d e) measureReal_nonneg) (S.mul_right K)
    calc H n d≤∑'e,w n e*K:=Si.tsum_le_tsum (fun e=>mul_le_mul_of_nonneg_left (hn d e) measureReal_nonneg) (S.mul_right K)
         _=K:=by rw [tsum_mul_right];change (∑'i,(sideLaw (originalTilt n)).real {i})*K=K;rw [one,one_mul]
  apply central_observable_mixture H _ H0 HB
  intro x
  apply central_observable_mixture (fun n e=>F n (indexedSide (temperature n) x) e)
    (f x) (fun n e=>non n _ e) (K:=K) _ (test x)
  filter_upwards [cap] with n hn e
  exact hn _ e

#print axioms central_observable_pair
end KiwiLean.R007.SideCLT
