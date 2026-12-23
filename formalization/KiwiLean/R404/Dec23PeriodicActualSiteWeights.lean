import KiwiLean.R404.Dec23AnchoredBulkSummation
import KiwiLean.R404.Dec23PeriodicTagZones
import KiwiLean.R404.Dec23PeriodicOrdinaryArmPrices
/-! Correct physical weights at every possible periodic pivot, including
the marked vertices themselves; their nearest-tag singularity is integrable. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PeriodicPlateau
open Set Finset MeasureTheory Real Pivotal ArmMenger
open scoped ENNReal Classical BigOperators

theorem quarter_price {d t e:ℝ}(dp:0<d)(tp:0<t)(fit:d≤8*t)(en:0≤e):
    t^(-e)≤(8:ℝ)^e*d^(-e):=by
  have sm:d/8≤t:=(div_le_iff₀ (by norm_num:0<(8:ℝ))).mpr (by linarith only [fit])
  have :=Real.rpow_le_rpow_of_nonpos (div_pos dp (by norm_num)) sm (neg_nonpos.mpr en)
  apply this.trans_eq
  rw [Real.div_rpow dp.le (by norm_num:0≤(8:ℝ)),Real.rpow_neg (by norm_num:0≤(8:ℝ)),div_inv_eq_mul,mul_comm]

theorem constant_arm_product {ι:Type*}(u:ι→Site)(p:Icc (0:ℝ) 1)(I:Finset ι){s:ℕ}(sp:0<s){R A:ℝ}
    (cap:TagPrices p R A)(fit:(s:ℝ)≤R):
    (∏j∈I,(siteLaw p).real (fullPlaneArm (u j) s))≤A^I.card*(s:ℝ)^(-((I.card:ℝ)*armExponent)):=by
  have H:=Finset.prod_le_prod₀ (fun j (_:j∈I)=>measureReal_nonneg (μ:=siteLaw p) (s:=fullPlaneArm (u j) s)) (fun j (_:j∈I)=>cap.one (u j) s sp fit)
  rw [Finset.prod_const,mul_pow,←Real.rpow_mul_natCast (Nat.cast_nonneg s)] at H
  exact H.trans_eq (by congr 2;ring)

def closeConstant (A:ℝ)(k:ℕ):ℝ:=A^k*((A*(8:ℝ)^(5/4:ℝ))*(A*(8:ℝ)^armExponent))
def farConstant (A:ℝ)(k:ℕ):ℝ:=A*A^(k+1)

namespace TaggedLayout

theorem far_priced {ι:Type*}[Fintype ι]{N s:ℕ}{c:Site}{u:ι→Site}(G:TaggedLayout N s c u)
include G
    (x:Site)(hx:x∈boxAround c N)(p:Icc (0:ℝ) 1)(v:ι→ι)(foreign:∀j,j≠v j)
    (far:∀j,4*s<latticeDist x (u j)){A R:ℝ}(cap:TagPrices p R A)(fit:(s:ℝ)≤R)(A1:1≤A){k:ℕ}(num:Fintype.card ι=k+1):
    price N u p x ≤ farConstant A k*((s:ℝ)^(-(5/4:ℝ))*(s:ℝ)^(-(((k:ℝ)+1)*armExponent))):=by
  have sp:=G.scale
  have one:=constant_arm_product u p Finset.univ (by omega:0<s) cap fit
  rw [Finset.card_univ,num,Nat.cast_add,Nat.cast_one] at one
  apply ((G.far_site x hx p v foreign far).trans (mul_le_mul (cap.four x s (by omega) fit) one
    (Finset.prod_nonneg (fun _ _=>measureReal_nonneg)) (mul_nonneg (zero_le_one.trans A1) (Real.rpow_nonneg (Nat.cast_nonneg s) _)))).trans_eq
  unfold farConstant;ring

theorem close_priced {ι:Type*}[Fintype ι]{N s:ℕ}{c:Site}{u:ι→Site}(G:TaggedLayout N s c u)
include G
    (x:Site)(hx:x∈boxAround c N)(p:Icc (0:ℝ) 1)(v:ι→ι)(foreign:∀j,j≠v j)(a:ι)
    (near:latticeDist x (u a)≤4*s){A R:ℝ}(cap:TagPrices p R A)(fit:(s:ℝ)≤R)(A1:1≤A){k:ℕ}(num:Fintype.card ι=k+1):
    price N u p x ≤ (closeConstant A k*(s:ℝ)^(-((k:ℝ)*armExponent)))*
      (shellDistance (u a) x^(-(5/4:ℝ))*shellDistance (u a) x^(-armExponent)):=by
  let d:=latticeDist x (u a)
  let D:=shellDistance (u a) x
  have de:D=1+(d:ℝ):=by simp only [D,shellDistance,d,latticeDist_comm (u a) x]
  have dp:0<D:=by rw [de];positivity
  have A0:=zero_le_one.trans A1
  have sp:=G.scale
  have ep:0≤armExponent:=by norm_num [armExponent]
  have one:=constant_arm_product u p (Finset.univ.erase a) (by omega:0<s) cap fit
  have ct:(Finset.univ.erase a).card=k:=by rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,num];omega
  rw [ct] at one
  let W:=A^k*(s:ℝ)^(-((k:ℝ)*armExponent))
  have wu:0≤W:=mul_nonneg (pow_nonneg A0 _) (Real.rpow_nonneg (Nat.cast_nonneg s) _)
  have sufficesWeight : 0≤(8:ℝ)^(5/4:ℝ)*D^(-(5/4:ℝ)):=by positivity
  have priceone : 0≤(8:ℝ)^armExponent*D^(-armExponent):=by positivity
  by_cases dd:8≤d
  · have t0:0<(d/4:ℕ):=by omega
    have ts:d/4≤s:=by change latticeDist x (u a)≤4*s at near;omega
    have tr:((d/4:ℕ):ℝ)≤R:=(Nat.cast_le.mpr ts).trans fit
    have dt:D≤8*((d/4:ℕ):ℝ):=by rw [de];exact_mod_cast (show 1+d≤8*(d/4) by omega)
    have h(e:ℝ)(e0:0≤e):((d/4:ℕ):ℝ)^(-e)≤(8:ℝ)^e*D^(-e):=quarter_price dp (Nat.cast_pos.mpr t0) dt e0
    have four:=(cap.four x (d/4) t0 tr).trans (mul_le_mul_of_nonneg_left (h _ (by norm_num)) A0)
    have single:=(cap.one (u a) (d/4) t0 tr).trans (mul_le_mul_of_nonneg_left (h _ ep) A0)
    let f(j:ι):ℕ:=if j=a then d/4 else s
    have er:(∏j∈Finset.univ.erase a,(siteLaw p).real (fullPlaneArm (u j) (f j)))=∏j∈Finset.univ.erase a,(siteLaw p).real (fullPlaneArm (u j) s):=by
      apply Finset.prod_congr rfl
      intro j hj
      simp only [f,(Finset.mem_erase.mp hj).1,↓reduceIte]
    have prod:(∏j,(siteLaw p).real (fullPlaneArm (u j) (f j)))≤(A*((8:ℝ)^armExponent*D^(-armExponent)))*W:=by
      rw [←Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),er]
      simp only [f,↓reduceIte]
      exact mul_le_mul single one (Finset.prod_nonneg (fun _ _=>measureReal_nonneg)) (mul_nonneg A0 priceone)
    have upper:=G.close_site x hx p v foreign a rfl near dd
    apply (upper.trans (mul_le_mul four prod (Finset.prod_nonneg (fun _ _=>measureReal_nonneg)) (mul_nonneg A0 sufficesWeight))).trans_eq
    dsimp only [W,D,closeConstant];ring
  · have dt:D≤8*(1:ℝ):=by rw [de];exact_mod_cast (show 1+d≤8*1 by omega)
    have h(e:ℝ)(e0:0≤e):1≤A*((8:ℝ)^e*D^(-e)):=by
      have j:=quarter_price dp zero_lt_one dt e0
      rw [Real.one_rpow] at j
      exact one_le_mul_of_one_le_of_one_le A1 j
    have mult:=one_le_mul_of_one_le_of_one_le (h _ (by norm_num:0≤5/4)) (h _ ep)
    apply ((G.microscopic_site x hx p v foreign a near).trans one).trans
    apply (le_mul_of_one_le_left wu mult).trans_eq
    dsimp only [W,D,closeConstant];ring

#print axioms far_priced
#print axioms close_priced
end TaggedLayout
end KiwiLean.R404.Triangular.PeriodicPlateau