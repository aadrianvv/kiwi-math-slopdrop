import KiwiLean.R007.WhiteLoads

/-! True forward and backward white-noise channel integrals for a finite
segment.  Adjacent segments concatenate affinely in opposite directions;
this keeps the exact zero boundary conditions without a null-event
conditioning or arbitrary versions of a two-point killed density. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set MeasureTheory Real Filter
open scoped RealInnerProductSpace
def seg (l r s:ℝ):Driving:=localLoad (Ioc l r) measurableSet_Ioc s
def leftToRight (l r:ℝ):Driving:=sqrt 2 • seg l r r
def rightToLeft (l r:ℝ):Driving:=sqrt 2 • seg l r l

theorem seg_ae (l r s:ℝ):⇑(seg l r s)=ᵐ[volume] (Ioc l r).indicator (fun x=>cusp (x-s)) :=
  localLoad_ae _ _ s

theorem seg_cut {l m r:ℝ}(lm:l≤m)(mr:m≤r)(s:ℝ):seg l r s=seg l m s+seg m r s:=by
  apply Lp.ext
  filter_upwards [seg_ae l r s,seg_ae l m s,seg_ae m r s,Lp.coeFn_add (seg l m s) (seg m r s)] with x w a b e
  rw [w,e]
  change _=(seg l m s) x+(seg m r s) x
  rw [a,b]
  by_cases L:x≤l
  · have M:x≤m:=L.trans lm
    simp [indicator,mem_Ioc,not_lt.mpr L,not_lt.mpr M]
  · have L':l<x:=lt_of_not_ge L
    by_cases M:x≤m
    · simp [indicator,mem_Ioc,L',M,M.trans mr,not_lt.mpr M]
    · have M':m<x:=lt_of_not_ge M
      by_cases R:x≤r <;> simp [indicator,mem_Ioc,L',M,M',R]

theorem seg_before {m r:ℝ} (mr:m≤r) (l:ℝ):seg l m r=exp (-(r-m)/2) • seg l m m:=by
  apply Lp.ext
  filter_upwards [seg_ae l m r,seg_ae l m m,Lp.coeFn_smul (exp (-(r-m)/2)) (seg l m m)] with x a b e
  rw [a,e]
  change _=exp (-(r-m)/2)*(seg l m m x)
  rw [b]
  by_cases hx:x∈Ioc l m
  · simp only [indicator_of_mem hx]
    have K:=before_factor (sub_nonneg.mpr mr) (sub_nonpos.mpr hx.2)
    rwa [show x-m-(r-m)=x-r by ring] at K
  · simp [hx]

theorem seg_after {l m:ℝ} (lm:l≤m) (r:ℝ):seg m r l=exp (-(m-l)/2) • seg m r m:=by
  apply Lp.ext
  filter_upwards [seg_ae m r l,seg_ae m r m,Lp.coeFn_smul (exp (-(m-l)/2)) (seg m r m)] with x a b e
  rw [a,e]
  change _=exp (-(m-l)/2)*(seg m r m x)
  rw [b]
  by_cases hx:x∈Ioc m r
  · simpa only [indicator_of_mem hx] using after_factor lm hx.1.le
  · simp [hx]

theorem channels_forward {l m r:ℝ}(lm:l≤m)(mr:m≤r):
    leftToRight l r=exp (-(r-m)/2) • leftToRight l m+leftToRight m r:=by
  unfold leftToRight
  rw [seg_cut lm mr,seg_before mr,smul_add,smul_comm (sqrt 2)]

theorem channels_backward {l m r:ℝ}(lm:l≤m)(mr:m≤r):
    rightToLeft l r=rightToLeft l m+exp (-(m-l)/2) • rightToLeft m r:=by
  unfold rightToLeft
  rw [seg_cut lm mr,seg_after lm,smul_add,smul_comm (sqrt 2)]

theorem finite_readout {t T:ℝ}(ht:t∈Icc 0 T):
    sqrt 2 • interior T t=leftToRight 0 t+rightToLeft t T :=by
  change sqrt 2 • seg 0 T t=_
  rw [seg_cut ht.1 ht.2,smul_add]
  rfl

theorem independent_segments {l m r:ℝ}(s t:ℝ) : ⟪seg l m s,seg m r t⟫=0 := by
  apply localLoad_orthogonal (Ioc l m) (Ioc m r) measurableSet_Ioc measurableSet_Ioc
  exact Set.disjoint_left.mpr fun _ hx hy=>hy.1.not_ge hx.2

#print axioms channels_forward
#print axioms channels_backward
#print axioms finite_readout
#print axioms independent_segments
end KiwiLean.R007.Gaussian
