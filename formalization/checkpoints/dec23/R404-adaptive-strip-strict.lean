import KiwiLean.R404.Dec23BoardHellinger
import KiwiLean.R398.Dec23CriticalStripWindows
import KiwiLean.R404.Dec23CriticalMaxArm
import KiwiLean.R404.TriangularArmTranslation
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
/-! In a physical strip, a site found by exploration from the left side has
an ordinary translated arm to that side. The critical expected explored
area is O((h+1)(w+1)^(1-5/48)), without any near-critical input. -/
noncomputable section
namespace KiwiLean.R404.Triangular.BoardExposure
open Set Filter Real MeasureTheory ProbabilityTheory KiwiLean.R398.Arm
open scoped ENNReal Classical Topology BigOperators

theorem expectation_by_sites (B A:Finset Site):
    ∑a:Leaf B A,fair a*(a.val.card:ℝ) =
      ∑x∈B,(siteLaw critical).real {ω|x∈reached B A ω}:=by
  let F(x:Site):Finset (Leaf B A):=Finset.univ.filter (fun a=>x∈a.val)
  have incl(a:Leaf B A):a.val⊆B:=by
    obtain ⟨ω,h⟩:=a.property;rw [←h];exact reached_sub_board _ _ _
  have one(a:Leaf B A):fair a*(a.val.card:ℝ)=∑x∈B,if x∈a.val then fair a else 0:=by
    rw [←Finset.sum_filter]
    have eq:B.filter (·∈a.val)=a.val:=by
      ext z;exact ⟨fun hz=>(Finset.mem_filter.mp hz).2,fun hz=>Finset.mem_filter.mpr ⟨incl a hz,hz⟩⟩
    rw [eq];simp [mul_comm]
  have site(x:Site):(∑a:Leaf B A,if x∈a.val then fair a else 0)=(siteLaw critical).real {ω|x∈reached B A ω}:=by
    rw [←Finset.sum_filter]
    change (∑a∈F x,(siteLaw critical).real (atom a))=_
    rw [mass_sum]
    congr 1;ext ω
    change reading B A ω∈F x ↔ x∈reached B A ω
    constructor
    · intro h;exact (Finset.mem_filter.mp h).2
    · intro h;exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
  calc _=∑a:Leaf B A,∑x∈B,if x∈a.val then fair a else 0:=Finset.sum_congr rfl (fun a _=>one a)
       _=∑x∈B,∑a:Leaf B A,if x∈a.val then fair a else 0:=Finset.sum_comm
       _=_:=Finset.sum_congr rfl (fun x _=>site x)

def coord (p:ℕ×ℕ):Site:=((p.1:ℤ),(p.2:ℤ))
def rectBoard (w h:ℕ):Finset Site:=((Finset.range (w+1))×ˢ(Finset.range (h+1))).image coord
def leftBoard (w h:ℕ):Finset Site:=(rectBoard w h).filter (fun z=>z.1=0)

theorem rectBoard_eq (w h:ℕ):(rectBoard w h:Set Site)=axisRectangle 0 0 w h:=by
  ext z
  change z∈rectBoard w h ↔ (0≤z.1 ∧ z.1≤0+(w:ℤ)) ∧ (0≤z.2 ∧ z.2≤0+(h:ℤ))
  constructor
  · intro hz;obtain ⟨⟨a,b⟩,mem,rfl⟩:=Finset.mem_image.mp hz
    obtain ⟨aa,bb⟩:=Finset.mem_product.mp mem
    have ax:=Finset.mem_range.mp aa;have byy:=Finset.mem_range.mp bb
    change (0≤(a:ℤ) ∧ (a:ℤ)≤0+(w:ℤ)) ∧ (0≤(b:ℤ) ∧ (b:ℤ)≤0+(h:ℤ));omega
  · rintro ⟨⟨x0,xw⟩,⟨y0,yh⟩⟩
    refine Finset.mem_image.mpr ⟨(z.1.toNat,z.2.toNat),Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩,?_⟩
    exact Prod.ext (Int.toNat_of_nonneg x0) (Int.toNat_of_nonneg y0)

def across (w h:ℕ):Finset (Leaf (rectBoard w h) (leftBoard w h)):=Finset.univ.filter (fun a=>∃x∈a.val,x.1=w)

theorem across_eq (w h:ℕ):
    (reading (rectBoard w h) (leftBoard w h)) ⁻¹' (across w h:Set (Leaf (rectBoard w h) (leftBoard w h)))=
    horizontalRect 0 0 w h:=by
  ext ω
  change reading (rectBoard w h) (leftBoard w h) ω∈across w h ↔ _
  simp only [across,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨z,hz,zw⟩
    obtain ⟨x,xt,walk⟩:=mem_reached.mp hz
    rw [rectBoard_eq] at walk
    exact ⟨x,z,(Finset.mem_filter.mp xt).2,by simpa only [zero_add] using zw,walk⟩
  · rintro ⟨x,z,x0,zw,walk⟩
    refine ⟨z,mem_reached.mpr ⟨x,Finset.mem_filter.mpr ⟨?_,x0⟩,?_⟩,by simpa only [zero_add] using zw⟩
    · change x∈(rectBoard w h:Set Site);rw [rectBoard_eq];exact walk.1.2
    · rwa [rectBoard_eq]

theorem reached_column_arm {w h a b:ℕ}:
    {ω|coord (a,b)∈reached (rectBoard w h) (leftBoard w h) ω}⊆fullPlaneArm (coord (a,b)) a:=by
  rintro ω hw
  obtain ⟨z,zz,path⟩:=mem_reached.mp hw
  have zero:z.1=0:=(Finset.mem_filter.mp zz).2
  refine ⟨z,?_,path.symm.mono inter_subset_left⟩
  change a≤max (z.1-(a:ℤ)).natAbs (z.2-(b:ℤ)).natAbs
  rw [zero,zero_sub,Int.natAbs_neg,Int.natAbs_natCast]
  exact le_max_left _ _

theorem side_power_sum (N:ℕ):
    ∑j∈Finset.range N,((j+1:ℕ):ℝ)^(-armExponent) ≤ (N:ℝ)^(1-armExponent)/(1-armExponent):=by
  let e:=1-armExponent
  have ep:0<e:=by norm_num [e,armExponent]
  have e1:e≤1:=by norm_num [e,armExponent]
  have inc(j:ℕ):e*((j+1:ℕ):ℝ)^(-armExponent)≤((j+1:ℕ):ℝ)^e-(j:ℝ)^e:=by
    let x:ℝ:=(j+1:ℕ)
    have xp:0<x:=by dsimp only [x];positivity
    have x1:1≤x:=by dsimp only [x];exact_mod_cast (show 1≤j+1 by omega)
    have lo:-1≤ -(1/x):=by
      have h:(1:ℝ)/x≤1:=(div_le_iff₀ xp).mpr (by simpa using x1)
      linarith
    have b:=rpow_one_add_le_one_add_mul_self lo ep.le e1
    have eq:1+ -(1/x)=(j:ℝ)/x:=by dsimp only [x];push_cast;field_simp;ring
    rw [eq,Real.div_rpow (Nat.cast_nonneg _) xp.le] at b
    have C: (j:ℝ)^e ≤ (1+e * -(1/x))*x^e:=(div_le_iff₀ (Real.rpow_pos_of_pos xp _)).mp b
    have factor:x^(-armExponent)=x^e/x:=by
      rw [show -armExponent=e-1 by dsimp only [e];ring,Real.rpow_sub xp,Real.rpow_one]
    change e*x^(-armExponent)≤x^e-(j:ℝ)^e
    rw [factor]
    rw [show (1+e * -(1/x))*x^e=x^e-e*(x^e/x) by ring] at C
    linarith only [C]
  apply (le_div_iff₀ ep).mpr
  rw [mul_comm,Finset.mul_sum]
  apply (Finset.sum_le_sum (s:=Finset.range N) (fun j _=>inc j)).trans
  have telescoping:(∑j∈Finset.range N,(((j+1:ℕ):ℝ)^e-(j:ℝ)^e))=(N:ℝ)^e-(0:ℝ)^e:=by
    induction N with
    | zero=>simp
    | succ n ih=>rw [Finset.sum_range_succ,ih];ring
  rw [telescoping,Real.zero_rpow ep.ne',sub_zero]

#print axioms expectation_by_sites
#print axioms across_eq
#print axioms reached_column_arm
end KiwiLean.R404.Triangular.BoardExposure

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

/-! Genuine moving RSW in the log-free scale-zero window, for BOTH site
colors and all smaller scales on the actual triangular board. This uses
only the critical one-arm limit and the unconditional true critical strip
bound, not any near-critical separation or clock input. -/
noncomputable section
namespace KiwiLean.R404.Triangular.BoardExposure
open Set Filter Real MeasureTheory ProbabilityTheory KiwiLean.R398.Arm
open scoped ENNReal Classical Topology BigOperators

theorem strip_hellinger_from_disk {c:ℝ}(cp:0<c)
    (lim:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c)):
    ∃C:ℝ,0<C ∧ ∀s:ℕ,1≤s→∀p:Icc (0:ℝ) 1, |2*(p:ℝ)-1|≤1/2 →
      let X:=horizontalRect 0 0 (803*s) s
      |sqrt ((siteLaw p).real X)-sqrt ((siteLaw critical).real X)|≤C*(|2*(p:ℝ)-1| *(s:ℝ)^(91/96:ℝ)):=by
  obtain ⟨K,_k,kp,_bp,arms⟩:=critical_box_arms_from_disk_limit cp lim
  obtain ⟨M,mp,sus⟩:=side_susceptibility kp (fun r rp=>(arms r rp).2)
  refine ⟨sqrt (2*M),Real.sqrt_pos.mpr (by positivity),?_⟩
  intro s s1 p small X
  have H:=hellinger (across (803*s) s) p small
  dsimp only at H
  rw [across_eq] at H
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (sqrt_nonneg _) (mul_nonneg (abs_nonneg _) (rpow_nonneg (Nat.cast_nonneg _) _)))).mp
  rw [sq_abs,mul_pow,Real.sq_sqrt (mul_pos (by norm_num) mp).le,mul_pow,sq_abs,←Real.rpow_mul_natCast (Nat.cast_nonneg s)]
  have scale:((91/96:ℝ)*↑(2:ℕ))=volumeExponent:=by norm_num [volumeExponent]
  rw [scale]
  exact H.trans ((mul_le_mul_of_nonneg_left (sus s s1) (by positivity)).trans_eq (by ring))

theorem log_free_two_color_strip_windows {c:ℝ}(cp:0<c)
    (lim:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c)):
    ∃e q:ℝ,0<e ∧ 0<q ∧ ∀m:ℕ,1≤m→∀p:Icc (0:ℝ) 1,|2*(p:ℝ)-1| *(m:ℝ)^(91/96:ℝ)≤e →
      RectPivotal.StripWindow p q m ∧ RectPivotal.StripWindow (unitInterval.symm p) q m:=by
  obtain ⟨C,Cp,H⟩:=strip_hellinger_from_disk cp lim
  obtain ⟨v,vp,fair⟩:=record_full_strip_bound
  let e:=min (1/2:ℝ) (sqrt v/(2*C))
  have ep:0<e:=lt_min (by norm_num) (div_pos (sqrt_pos.mpr vp) (by positivity))
  have q:0<v/4:=by positivity
  have one (m:ℕ)(hm:1≤m)(p:Icc (0:ℝ) 1)(small:|2*(p:ℝ)-1| *(m:ℝ)^(91/96:ℝ)≤e):RectPivotal.StripWindow p (v/4) m:=by
    refine ⟨q,?_⟩
    intro s sp sm
    have ms:1≤(m:ℝ)^(91/96:ℝ):=Real.one_le_rpow (by exact_mod_cast hm) (by norm_num)
    have bias:|2*(p:ℝ)-1|≤1/2:=(le_mul_of_one_le_right (abs_nonneg _) ms).trans (small.trans (min_le_left _ _))
    have win:|2*(p:ℝ)-1| *(s:ℝ)^(91/96:ℝ)≤e:=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast sm) (by norm_num : (0:ℝ)≤91/96)) (abs_nonneg _)).trans small
    let X:=horizontalRect 0 0 (803*s) s
    have err:=abs_le.mp (H s sp p bias)
    have f: sqrt v≤sqrt ((siteLaw critical).real X):=Real.sqrt_le_sqrt (fair s sp)
    have pay:C*(|2*(p:ℝ)-1| *(s:ℝ)^(91/96:ℝ))≤sqrt v/2:=by
      have hh:=(le_div_iff₀ (mul_pos (by norm_num:(0:ℝ)<2) Cp)).mp (win.trans (min_le_right _ _))
      linarith
    have lower:sqrt v/2≤sqrt ((siteLaw p).real X):=by linarith only [f,err.1,pay]
    have squared:=(sq_le_sq₀ (div_nonneg (sqrt_nonneg v) (by norm_num)) (sqrt_nonneg _)).mpr lower
    rw [Real.sq_sqrt (show 0≤(siteLaw p).real X from measureReal_nonneg)] at squared
    nlinarith only [squared,Real.sq_sqrt vp.le]
  refine ⟨e,v/4,ep,q,?_⟩
  intro m hm p small
  refine ⟨one m hm p small,one m hm _ ?_⟩
  change |2*(1-(p:ℝ))-1| *(m:ℝ)^(91/96:ℝ)≤e
  rwa [show 2*(1-(p:ℝ))-1= -(2*(p:ℝ)-1) by ring,abs_neg]

#print axioms strip_hellinger_from_disk
#print axioms log_free_two_color_strip_windows
end KiwiLean.R404.Triangular.BoardExposure