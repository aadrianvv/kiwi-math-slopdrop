import KiwiLean.R404.Dec23SmallFourBudget
import KiwiLean.R404.Dec23FourArmFisherBootstrap
import KiwiLean.R404.TriangularArmTranslation
/-! Genuine ordinary single-arm, same-colour annular, and fixed-root
four-arm prices at every scale below a growing cutoff with vanishing
scaled bias. Uniform also at all the *intermediate* biases in genuine
finite Russo. These are consequences, not joint arm priors. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PeriodicPlateau
open Set Filter MeasureTheory Real Pivotal KiwiLean.R398.Arm
open scoped ENNReal Classical Topology

structure TagPrices (p:Icc (0:ℝ) 1)(R A:ℝ):Prop where
  one:∀x:Site,∀k:ℕ,0<k→(k:ℝ)≤R→(siteLaw p).real (fullPlaneArm x k)≤A*(k:ℝ)^(-armExponent)
  four:∀x:Site,∀k:ℕ,0<k→(k:ℝ)≤R→(siteLaw p).real {w|FourBox w x k}≤A*(k:ℝ)^(-(5/4:ℝ))
  ann:∀x:Site,∀s t:ℕ,2≤s→s≤t→(t:ℝ)≤R→(siteLaw p).real {w|OpenAnnulus w x s t}≤A*((s:ℝ)/t)^armExponent

theorem eventual_tag_prices {M D K:ℝ}(env:CriticalEnvelope M D)(K1:1≤K)(uniform:UniformFourBoxWindow 1 K):
    ∃A:ℝ,1≤A ∧ ∀{ι:Type*}{l:Filter ι}(R:ι→ℝ)(p:ι→Icc (0:ℝ) 1),Tendsto R l atTop→
       Tendsto (fun n=>|(p n:ℝ)-(critical:ℝ)| * (R n)^(3/4:ℝ)) l (𝓝 0)→
       ∀ᶠ n in l,∀u:Icc (0:ℝ) 1,|(u:ℝ)-(critical:ℝ)| ≤ |(p n:ℝ)-(critical:ℝ)| →TagPrices u (R n) A:=by
  let V:=tripleCoeff M D K
  let B:=pivotalSumConstant (completeCoeff M D V)
  let A:=max K (max ((M+1)*2^armExponent) (completeCoeff M D K))
  refine ⟨A,K1.trans (le_max_left _ _),?_⟩
  intro ι l R p inf small
  have multiplied:Tendsto (fun n=>B*(|(p n:ℝ)-(critical:ℝ)| *(R n)^(3/4:ℝ))) l (𝓝 0):=by
    simpa only [mul_zero] using small.const_mul B
  filter_upwards [inf.eventually uniform,inf.eventually (eventually_ge_atTop (1:ℝ)),small.eventually (eventually_lt_nhds (by norm_num:(0:ℝ)<1/4)),
    multiplied.eventually (eventually_lt_nhds (by norm_num:(0:ℝ)<1))] with n raw R1 tiny prod
  let r:=R n
  let v:=p n
  have Rp:0<r:=zero_lt_one.trans_le R1
  have pow:1≤r^(3/4:ℝ):=Real.one_le_rpow R1 (by norm_num)
  have pert:|(v:ℝ)-(critical:ℝ)| *r^(3/4:ℝ)≤1/4:=tiny.le
  have four(u:Icc (0:ℝ) 1)(near:|(u:ℝ)-(critical:ℝ)|≤|(v:ℝ)-(critical:ℝ)|):FourPower u r K:=by
    apply raw
    rw [one_mul,Real.rpow_neg Rp.le,←one_div,le_div_iff₀ (Real.rpow_pos_of_pos Rp _)]
    exact (mul_le_mul_of_nonneg_right near (Real.rpow_nonneg Rp.le _)).trans (pert.trans (by norm_num))
  have ready:FourReady v r K M D:=by
    refine ⟨(le_mul_of_one_le_right (abs_nonneg _) pow).trans pert,?_,fun u hu=>four u (closer ⟨hu.1.le,hu.2.le⟩)⟩
    change |(v:ℝ)-(critical:ℝ)| * (B*r^(3/4:ℝ))≤1
    calc _=B*(|(v:ℝ)-(critical:ℝ)| *r^(3/4:ℝ)):=by ring
         _≤1:=prod.le
  intro u near
  have half:halfArm u r M:=fun x xp xr=>ready.point env K1 x xp (by linarith only [xr,Rp]) u near
  refine ⟨?_,?_,?_⟩
  · intro x k kp kr
    have pos:0<(k:ℝ):=by exact_mod_cast kp
    have rawU:=ready.point env K1 ((k:ℝ)/2) (half_pos pos) (by linarith only [kr,pos]) u near
    have hi:euclideanArmProb u ((k:ℝ)/2)≤(M+1)*((k:ℝ)/2)^(-armExponent):=by
      rw [Real.rpow_neg (half_pos pos).le,←div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos (half_pos pos) _),mul_comm]
      exact rawU
    rw [fullPlaneArm_measureReal_eq_origin,origin_fullPlaneArm_eq_radius kp]
    apply ((box_arm_sandwich u kp).2.trans hi).trans
    rw [Real.div_rpow pos.le (by norm_num:0≤(2:ℝ)),Real.rpow_neg (by norm_num:0≤(2:ℝ)),div_inv_eq_mul,←mul_assoc,mul_comm (M+1) _]
    calc _=((M+1)*2^armExponent)*(k:ℝ)^(-armExponent):=by ring
         _≤_:=mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (Real.rpow_nonneg pos.le _)
  · intro x k kp kr
    exact (four u near x k kp (by linarith only [kr,Rp])).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  · intro x s t sp st tr
    have pay:=(annulus_at_le_origin u x s t).trans (half.annCost env sp st (by linarith only [tr,Rp]) K)
    exact pay.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (Real.rpow_nonneg (by positivity) _))

#print axioms eventual_tag_prices
end KiwiLean.R404.Triangular.PeriodicPlateau