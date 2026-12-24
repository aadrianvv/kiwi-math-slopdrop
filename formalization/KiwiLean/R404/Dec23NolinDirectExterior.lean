import KiwiLean.R404.Dec23KestenExterior

/-! Alternative all-bias exterior bridge using the native axial rhombus
throughout. Prior inputs are Nolin (2008), Proposition 32 (the upper
half of Eq. 7.13 at the first square failure) and Remark 38, Eq. 7.23
for k=2, with the same characteristic length and the minority colour.
No fixed Cartesian-to-rhombus identification or new RSW aspect-ratio
assumption is needed. The length bound follows from the actual disk
four-arm prefactor and the checked ordered rhombus lower bound. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin
open Set Filter Real MeasureTheory KiwiLean.R398.Arm Clock
open scoped ENNReal Classical Topology

theorem near_length_upper_from_first_failure {T:ℝ→Set Site}{C d:ℝ}
    (disk:DiskInput T C d) {ε:ℝ}(raw:UpperAtFirstFailure ε):
    ∃u K:ℝ,0<u ∧ 0<K ∧ ∀p:Icc (0:ℝ) 1,p≠critical→|(p:ℝ)-(critical:ℝ)|≤u→
      (crossingLength ε p:ℝ)≤K*referenceRadius p:=by
  obtain ⟨u,G,up,Gp,prod⟩:=raw
  obtain ⟨a,ap,law⟩:=critical_ordered_lower_of_disk disk
  obtain ⟨N,high⟩:=eventually_atTop.mp law
  let k:=max ((N:ℝ)+1) ((G/a)^(4/3:ℝ)+1)
  have kp:0<k:=(by positivity:0<(N:ℝ)+1).trans_le (le_max_left _ _)
  refine ⟨u,k,up,kp,?_⟩
  intro p pc near
  let n:=crossingLength ε p
  let δ:ℝ:=|(p:ℝ)-(critical:ℝ)|
  have dp:0<δ:=abs_pos.mpr (sub_ne_zero.mpr (fun z=>pc (Subtype.ext z)))
  have rr:1≤referenceRadius p:=referenceRadius_ge_one p (fun z=>pc (Subtype.ext z))
  obtain ⟨_,upper⟩:=prod p pc near
  have np:0<(n:ℝ):=Nat.cast_pos.mpr (crossingLength_pos ε p)
  by_cases large:N≤n
  · have lower:=high n large
    have split:(n:ℝ)^(5/4:ℝ)*(n:ℝ)^(3/4:ℝ)=(n:ℝ)^2:=by
      rw [←Real.rpow_add np,show (5/4:ℝ)+3/4=2 by norm_num,Real.rpow_two]
    have kprod:a*(δ*(n:ℝ)^(3/4:ℝ))≤G:=calc
      _ ≤ (weight critical alternatingFour 0 n*(n:ℝ)^(5/4:ℝ))*(δ*(n:ℝ)^(3/4:ℝ)):=
        mul_le_mul_of_nonneg_right lower (mul_nonneg dp.le (Real.rpow_nonneg np.le _))
      _ = δ*(n:ℝ)^2*weight critical alternatingFour 0 n:=by rw [←split];ring
      _ ≤ _:=upper
    have frac:(n:ℝ)^(3/4:ℝ)≤(G/a)/δ:=by
      apply (le_div_iff₀ dp).mpr
      apply (le_div_iff₀ ap).mpr
      nlinarith only [kprod]
    have bound:=Real.rpow_le_rpow (Real.rpow_nonneg np.le _) frac (by norm_num:(0:ℝ)≤4/3)
    rw [←Real.rpow_mul np.le,show (3/4:ℝ)*(4/3)=1 by norm_num,Real.rpow_one,Real.div_rpow (div_pos Gp ap).le dp.le,div_eq_mul_inv,←Real.rpow_neg dp.le] at bound
    change (n:ℝ)≤(G/a)^(4/3:ℝ)*referenceRadius p at bound
    exact bound.trans (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)) (zero_le_one.trans rr))
  have low:(n:ℝ)≤(N:ℝ):=by exact_mod_cast (lt_of_not_ge large).le
  exact low.trans (((le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _)).trans (le_mul_of_one_le_right kp.le rr))

/-- The probability in the prior is exactly `easyCross`, the horizontal
crossing of the axial parallelogram of aspect two; the same minority
length is used for p and 1-p. (Nolin, Remark 38, Eq. 7.23.) -/
theorem exterior_from_nolin_product_and_easy_decay {T:ℝ→Set Site}{C d:ℝ}
    (disk:DiskInput T C d) {ε A c:ℝ}(Ap:0<A)(cp:0<c)(raw:UpperAtFirstFailure ε)
    (tail:∀p:Icc (0:ℝ) 1,p≠critical→∀n:ℕ,0<n→
      easyCross (minority p) n≤A*exp (-(c*(n:ℝ)/(crossingLength ε p:ℝ)))):
    OffCriticalCrossingDecay:=by
  obtain ⟨u,K,up,Kp,H⟩:=near_length_upper_from_first_failure disk raw
  apply outside_decay_from_one_measured_scale
  have decay:Tendsto (fun z:ℝ=>(81*A)*exp (-(c*z))) atTop (𝓝 0):=by
    have d':Tendsto (fun z:ℝ=> -(c*z)) atTop atBot:=tendsto_neg_atTop_atBot.comp ((tendsto_const_mul_atTop_of_pos cp).mpr tendsto_id)
    simpa only [Function.comp_apply,mul_zero] using (tendsto_exp_atBot.comp d').const_mul (81*A)
  obtain ⟨s₀,small⟩:=eventually_atTop.mp (decay.eventually (eventually_lt_nhds (exp_pos (-1))))
  let S:=max 1 s₀
  have S1:1≤S:=le_max_left _ _
  have Sp:0<S:=zero_lt_one.trans_le S1
  refine ⟨u,S*K+2,up,by positivity,?_⟩
  intro p pc gap
  let L:=crossingLength ε p
  have Lpos:0<(L:ℝ):=Nat.cast_pos.mpr (crossingLength_pos ε p)
  have rr:1≤referenceRadius p:=referenceRadius_ge_one p (fun z=>pc (Subtype.ext z))
  let n:=⌈S*(L:ℝ)⌉₊
  have ceil:S*(L:ℝ)≤(n:ℝ):=Nat.le_ceil _
  have cup:(n:ℝ)<S*(L:ℝ)+1:=Nat.ceil_lt_add_one (mul_nonneg Sp.le Lpos.le)
  have np:0<n:=Nat.cast_pos.mp ((mul_pos Sp Lpos).trans_le ceil)
  refine ⟨n,np,?_,?_⟩
  · have Lupper:=H p pc gap
    have H' := mul_le_mul_of_nonneg_left Lupper Sp.le
    change (n:ℝ)+1≤(S*K+2)*referenceRadius p
    nlinarith only [cup,H',rr]
  · have ratio:S≤(n:ℝ)/(L:ℝ):=(le_div_iff₀ Lpos).mpr ceil
    have ex:exp (-(c*(n:ℝ)/(L:ℝ)))≤exp (-(c*S)):=exp_le_exp.mpr (by rw [mul_div_assoc];exact neg_le_neg (mul_le_mul_of_nonneg_left ratio cp.le))
    calc 81*easyCross (minority p) n≤81*(A*exp (-(c*(n:ℝ)/(L:ℝ)))):=mul_le_mul_of_nonneg_left (tail p pc n np) (by norm_num)
         _=(81*A)*exp (-(c*(n:ℝ)/(L:ℝ))) :=by ring
         _≤(81*A)*exp (-(c*S)):=mul_le_mul_of_nonneg_left ex (by positivity)
         _≤_ := (small S (le_max_right _ _)).le

#print axioms near_length_upper_from_first_failure
#print axioms exterior_from_nolin_product_and_easy_decay
end KiwiLean.R404.Triangular.Nolin
