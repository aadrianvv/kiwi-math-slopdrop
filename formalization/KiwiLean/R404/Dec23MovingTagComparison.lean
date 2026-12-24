import KiwiLean.R404.Dec23ManyTagHolder
import KiwiLean.R404.Dec23PeriodicCompactPrices
import KiwiLean.R404.Dec23SampledTagCrops
/-! In every compact signed-bias window, changing a *physical* Bernoulli
parameter by o(R^{-3/4}) changes ordinary whole-plane many-point connectivity
by o(R^{-j·5/48}). Both the law and tags are genuine lattice objects. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PeriodicPlateau
open Set Filter Real Metric MeasureTheory Pivotal ArmMenger KiwiLean.R398.Arm
open scoped ENNReal Classical Topology BigOperators

theorem middle_tilt {x y w c t J:ℝ}(tp:0<t)(wx:w∈Set.uIcc x y)
    (hx:|x-c| * t≤J)(hy:|y-c| * t≤J):|w-c| * t≤J:=by
  have side (a:ℝ)(h:|a-c| * t≤J):a∈Set.Icc (c-J/t) (c+J/t):=by
    obtain ⟨l,r⟩:=abs_le.mp ((le_div_iff₀ tp).mpr h)
    exact ⟨by linarith only [l],by linarith only [r]⟩
  have m:=Set.uIcc_subset_Icc (side x hx) (side y hy) wx
  exact (le_div_iff₀ tp).mp (abs_le.mpr ⟨by linarith only [m.1],by linarith only [m.2]⟩)

theorem true_moving_many_tag_change {β ι:Type*} [Fintype ι] [Nonempty ι]{l:Filter β}
    {M D K:ℝ}(env:CriticalEnvelope M D)(K1:1≤K)(uniform:UniformFourBoxWindow 1 K)
    (v:ι→ℝ×ℝ)(inj:Function.Injective v)(z:ι)(foreign:ι→ι)(diff:∀j,j≠foreign j)
    (R:β→ℝ)(p q:β→Icc (0:ℝ) 1)(inf:Tendsto R l atTop){J:ℝ}(J0:0≤J)
    (endcaps:∀ᶠ n in l,|(p n:ℝ)-(critical:ℝ)| * (R n)^(3/4:ℝ)≤J ∧ |(q n:ℝ)-(critical:ℝ)| * (R n)^(3/4:ℝ)≤J)
    (near:Tendsto (fun n=>|(q n:ℝ)-p n| * (R n)^(3/4:ℝ)) l (𝓝 0)):
    Tendsto (fun n=>let u:=fun j=>latticeFloorSite (R n) (v j)
         (R n)^((Fintype.card ι:ℝ)*armExponent) * |(siteLaw (q n)).real (planeRoot (u z) u)-(siteLaw (p n)).real (planeRoot (u z) u)|) l (𝓝 0):=by
  obtain ⟨A,A1,has⟩:=compact_tag_fraction env K1 uniform
  obtain ⟨e,T,ep,e1,localPrices⟩:=has J J0
  obtain ⟨a,ap,ae,b,big,layout⟩:=floor_tag_crops v inj z ep
  let s (n:β):ℕ:=⌊a*R n⌋₊
  let u (n:β)(j:ι):Site:=latticeFloorSite (R n) (v j)
  let d (n:β):ℝ:=|(q n:ℝ)-p n| * (s n:ℝ)^(3/4:ℝ)
  let E (n:β):= |(siteLaw (q n)).real (planeRoot (u n z) (u n))-(siteLaw (p n)).real (planeRoot (u n z) (u n))|
  let k:=Fintype.card ι-1
  have num:Fintype.card ι=k+1:=by dsimp only [k];have H:=Fintype.card_pos (α:=ι);omega
  let h:=((k:ℝ)+1)*armExponent
  have posR:=inf.eventually (eventually_gt_atTop (0:ℝ))
  have floorup:Tendsto (fun n=>(s n:ℝ)) l atTop:=tendsto_natCast_atTop_atTop.comp
    (tendsto_nat_floor_atTop.comp (inf.const_mul_atTop ap))
  have scale:∀ᶠ n in l,0<R n ∧ T≤(s n:ℝ) ∧ (s n:ℝ)≤e*R n ∧ (s n:ℝ)≤R n:=by
    filter_upwards [posR,floorup.eventually (eventually_ge_atTop T)] with n rp lo
    have le: (s n:ℝ)≤a*R n:=Nat.floor_le (mul_nonneg ap.le rp.le)
    exact ⟨rp,lo,le.trans (mul_le_mul_of_nonneg_right ae rp.le),le.trans (by nlinarith only [mul_le_mul_of_nonneg_right (ae.trans e1) rp.le])⟩
  have d0:Tendsto d l (𝓝 0):=by
    apply squeeze_zero' (Eventually.of_forall (fun n=>mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))) _ near
    filter_upwards [scale] with n sc
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) sc.2.2.2 (by norm_num)) (abs_nonneg _)
  obtain ⟨γ,gp,_,P,_Pp,H⟩:=physical_many_tag_holder
  let C:=P*(2*A^(k+1)+normalizedTorusConst k A b)
  have dp:Tendsto (fun n=>(d n)^γ) l (𝓝 0):=by
    simpa only [Real.zero_rpow gp.ne',Function.comp_def] using (Real.continuousAt_rpow_const (0:ℝ) γ (Or.inr gp.le)).tendsto.comp d0
  have H0:Tendsto (fun n=>(s n:ℝ)^h*E n) l (𝓝 0):=by
    apply squeeze_zero' (Eventually.of_forall (fun n=>mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (abs_nonneg _))) _ (by simpa only [mul_zero] using dp.const_mul C)
    filter_upwards [inf.eventually layout,scale,endcaps,d0.eventually (Iio_mem_nhds zero_lt_one)] with n geom sc both small
    have sn:0<(s n:ℝ):=by exact_mod_cast (show 0<s n by have g:=geom.1;change 2≤s n at g;omega)
    apply H z (p n) (q n) foreign diff big geom.1 geom.2.1 geom.2.2 A1 _ num small.le
    intro w between
    exact localPrices (R n) (s n:ℝ) sc.2.1 sc.1 sn sc.2.2.1 w
      (middle_tilt (Real.rpow_pos_of_pos sc.1 _) between both.1 both.2)
  have sr:Tendsto (fun n=>(s n:ℝ)/(R n)) l (𝓝 a):=(tendsto_nat_floor_mul_div_atTop ap.le).comp inf
  have inv:Tendsto (fun n=>(R n)/(s n:ℝ)) l (𝓝 a⁻¹):=by simpa only [inv_div] using sr.inv₀ ap.ne'
  have ratio:= (Real.continuousAt_rpow_const a⁻¹ h (Or.inl (inv_ne_zero ap.ne'))).tendsto.comp inv
  have joint:=ratio.mul H0
  rw [mul_zero] at joint
  refine joint.congr' ?_
  filter_upwards [posR,inf.eventually layout] with n rp geom
  have sn:0<(s n:ℝ):=by exact_mod_cast (show 0<s n by have g:=geom.1;change 2≤s n at g;omega)
  have cst:(Fintype.card ι:ℝ)*armExponent=h:=by rw [num,Nat.cast_add,Nat.cast_one]
  change ((R n)/(s n:ℝ))^h*((s n:ℝ)^h*E n)=(R n)^((Fintype.card ι:ℝ)*armExponent)*E n
  rw [cst, Real.div_rpow rp.le sn.le,←mul_assoc,div_mul_cancel₀ _ (Real.rpow_pos_of_pos sn _).ne']

#print axioms true_moving_many_tag_change
end KiwiLean.R404.Triangular.PeriodicPlateau
