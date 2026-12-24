import KiwiLean.R404.Dec23SideExploration
noncomputable section
namespace KiwiLean.R404.Triangular.BoardExposure
open Set Filter Real MeasureTheory ProbabilityTheory KiwiLean.R398.Arm
open scoped ENNReal Classical Topology BigOperators

theorem side_susceptibility {K:ℝ}(_kp:0<K)
    (arms:∀r:ℕ,0<r→(siteLaw critical).real {ω|(r:ℝ≥0∞)≤clusterRadius ω}≤K*(r:ℝ)^(-armExponent)):
    ∃M:ℝ,0<M ∧ ∀s:ℕ,1≤s→let w:=803*s
      ∑a:Leaf (rectBoard w s) (leftBoard w s),fair a*(a.val.card:ℝ)≤ M*(s:ℝ)^(volumeExponent):=by
  let e:=1-armExponent
  have ep:0<e:=by norm_num [e,armExponent]
  have ap:0<armExponent:=by norm_num [armExponent]
  let C:=max 1 K*2^armExponent
  have C1:1≤C:=by
    calc (1:ℝ)=1*1:=by norm_num
         _≤max 1 K*2^armExponent:=mul_le_mul (le_max_left 1 K) (Real.one_le_rpow (by norm_num:(1:ℝ)≤2) ap.le) zero_le_one (zero_le_one.trans (le_max_left _ _))
  let M:=2*C*(804:ℝ)^e/e
  refine ⟨M,div_pos (mul_pos (mul_pos (by norm_num) (zero_lt_one.trans_le C1)) (Real.rpow_pos_of_pos (by norm_num) _)) ep,?_⟩
  intro s s1 w
  have ns:0<(s:ℝ):=by exact_mod_cast s1
  let B:=rectBoard w s
  let A:=leftBoard w s
  let mass(x:Site):ℝ:=(siteLaw critical).real {ω|x∈reached B A ω}
  have pay(a b:ℕ):mass (coord (a,b))≤C*((a+1:ℕ):ℝ)^(-armExponent):=by
    rcases Nat.eq_zero_or_pos a with eq|pos
    · subst a;simpa only [Nat.zero_add,Nat.cast_one,Real.one_rpow,mul_one] using (show mass (coord (0,b))≤C from (show mass (coord (0,b))≤1 from measureReal_le_one).trans C1)
    have fd:mass (coord (a,b))≤(siteLaw critical).real (fullPlaneArm (coord (a,b)) a):=measureReal_mono reached_column_arm (measure_ne_top _ _)
    rw [fullPlaneArm_measureReal_eq_origin,origin_fullPlaneArm_eq_radius pos] at fd
    have aa:0<(a:ℝ):=Nat.cast_pos.mpr pos
    have inv:((a:ℝ)+1)^armExponent≤2^armExponent*(a:ℝ)^armExponent:=by
      rw [←Real.mul_rpow (by norm_num:(0:ℝ)≤2) aa.le]
      apply Real.rpow_le_rpow (by positivity) _ ap.le
      have g:(1:ℝ)≤a:=by exact_mod_cast pos
      linarith
    have order:=fd.trans (arms a pos)
    rw [Real.rpow_neg aa.le,←div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos aa _)] at order
    rw [Nat.cast_add_one,Real.rpow_neg (by positivity),←div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) _)]
    calc _≤mass (coord (a,b))*(2^armExponent*(a:ℝ)^armExponent):=
            mul_le_mul_of_nonneg_left inv (show 0≤mass _ from measureReal_nonneg)
         _=(mass (coord (a,b))*(a:ℝ)^armExponent)*2^armExponent:=by ring
         _≤C:=mul_le_mul_of_nonneg_right (order.trans (le_max_right _ _)) (Real.rpow_nonneg (by norm_num) _)
  rw [expectation_by_sites]
  change ∑x∈B,mass x ≤ M*(s:ℝ)^volumeExponent
  have eq:∑x∈B,mass x = ∑q∈((Finset.range (w+1))×ˢ(Finset.range (s+1))),mass (coord q):=by
    apply Finset.sum_image;intro x _ y _ same
    apply Prod.ext
    · exact_mod_cast (show (x.1:ℤ)=(y.1:ℤ) from congrArg Prod.fst same)
    · exact_mod_cast (show (x.2:ℤ)=(y.2:ℤ) from congrArg Prod.snd same)
  rw [eq,Finset.sum_product]
  have total: (∑a∈Finset.range (w+1),∑b∈Finset.range (s+1),mass (coord (a,b))) ≤
      ((s+1:ℕ):ℝ)*C*((w+1:ℕ):ℝ)^e/e:=by
    calc _≤∑a∈Finset.range (w+1),∑_b∈Finset.range (s+1),C*((a+1:ℕ):ℝ)^(-armExponent):=
            Finset.sum_le_sum (fun a _=>Finset.sum_le_sum (fun b _=>pay a b))
         _=(((s+1:ℕ):ℝ)*C)*(∑a∈Finset.range (w+1),((a+1:ℕ):ℝ)^(-armExponent)):=by
            simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,←mul_assoc,Finset.mul_sum]
         _≤(((s+1:ℕ):ℝ)*C)*(((w+1:ℕ):ℝ)^e/e):=
            mul_le_mul_of_nonneg_left (side_power_sum (w+1)) (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans C1))
         _=_:=by ring
  apply total.trans
  have width:((w+1:ℕ):ℝ)≤804*(s:ℝ):=by
    dsimp only [w]
    push_cast
    have hi:(1:ℝ)≤s:=by exact_mod_cast s1
    linarith
  have height:((s+1:ℕ):ℝ)≤2*(s:ℝ):=by
    push_cast
    have hi:(1:ℝ)≤s:=by exact_mod_cast s1
    linarith
  have wx:=Real.rpow_le_rpow (Nat.cast_nonneg (w+1)) width ep.le
  calc _≤(2*(s:ℝ)*C)*(804*(s:ℝ))^e/e:=div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right height (zero_le_one.trans C1)) wx (Real.rpow_nonneg (Nat.cast_nonneg _) _) (mul_nonneg (by positivity) (zero_le_one.trans C1))) ep.le
       _=M*(s:ℝ)^volumeExponent:=by
          rw [Real.mul_rpow (by norm_num:(0:ℝ)≤804) ns.le]
          have ex:(s:ℝ)*(s:ℝ)^e=(s:ℝ)^volumeExponent:=by
            conv_lhs=>lhs;rw [←Real.rpow_one (s:ℝ)]
            rw [←Real.rpow_add ns];congr 1;norm_num [e,armExponent,volumeExponent]
          dsimp only [M];rw [←ex];ring

#print axioms side_susceptibility
end KiwiLean.R404.Triangular.BoardExposure