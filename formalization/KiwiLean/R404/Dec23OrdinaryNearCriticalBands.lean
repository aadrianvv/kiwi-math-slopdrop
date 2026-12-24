import KiwiLean.R404.Dec23UniformBandExcisions
import KiwiLean.R404.Dec23LeadingCofinalBands

/-! No rooted band intensity is an input in this reduction. At each moving
nearcritical argument it suffices to have the ordinary weak laws of
finite-domain, site-averaged *unlabelled* cluster occupations on a cofinal
sequence of inner/outer spatial cutoffs and continuity-level area bands. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real MeasureTheory
open scoped ENNReal Topology

structure OrdinaryApertureBand (x:ℝ) (h:ℕ) where
  start : ℕ→ℕ
  len : ℕ→ℕ
  width : ℝ
  pos : 0<width
  width_limit : Tendsto (fun n:ℕ=>(len n:ℝ)/(n:ℝ)) atTop (𝓝 width)
  aperture : ∀ᶠ n:ℕ in atTop,0<len n ∧ start n+len n≤n ∧ (((start n+len n:ℕ):ℝ)/(n:ℝ))≤1/(h:ℝ)
  weak : ∀j:ℕ,0<j→∃β A:ℝ,0<β ∧ β≤1/(8*(j:ℝ)) ∧ (j:ℝ)≤A ∧ ∃ν:ProbabilityMeasure ℝ,
      ∀(m:ℕ→ℕ)(p:ℕ→Icc (0:ℝ) 1),Tendsto m atTop atTop → Tendsto (fun n=>leadingArgument (m n) (p n)) atTop (𝓝 x) →
      Tendsto (fun n=>trimmedAreaLaw (p n) 0 (m n) ⌈A*volumeRadius (m n)⌉₊ ⌊β*volumeRadius (m n)⌋₊
         (m n+start (m n)) (m n+start (m n)+len (m n))) atTop (𝓝 ν)

theorem mesoscopic_intensity_from_ordinary_area {x:ℝ} {h:ℕ} (T:OrdinaryApertureBand x h)
    (arms:UniformCardinalityArms (|x|+1)) (esc:UniformFiniteEscape):Nonempty (MesoscopicMassLaw x h):=by
  obtain ⟨err,zero,cost⟩:=uniform_band_cutoff_price arms esc
  obtain ⟨K,Kp,arm⟩:=arms
  let k:=fun n=>n+T.start n
  let w:=T.len
  let z:=fun n:ℕ=>(n:ℝ)^(5/91:ℝ)
  let a:=fun n:ℕ=>fun p:Icc (0:ℝ) 1=>z n*(siteLaw p).real (volumeCardinalInterval (k n) (w n))
  let err':=fun j:ℕ=>err j+1/(j:ℝ)
  have zero':Tendsto err' atTop (𝓝 0):=by simpa only [err',one_div,add_zero] using zero.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have near (j:ℕ) (jp:0<j): ∃L:ℝ,∀(m:ℕ→ℕ)(p:ℕ→Icc (0:ℝ) 1),Tendsto m atTop atTop →
     Tendsto (fun n=>leadingArgument (m n) (p n)) atTop (𝓝 x) → ∀ᶠ n:ℕ in atTop,|a (m n) (p n)-L|≤err' j:=by
    obtain ⟨β,A,bp,bs,Alo,ν,raw⟩:=T.weak j jp
    let L:=∫u:ℝ,max 0 u ∂(ν:Measure ℝ)
    refine ⟨L,?_⟩
    intro m p inf arg
    let r:=fun n:ℕ=>⌈A*volumeRadius (m n)⌉₊
    let t:=fun n:ℕ=>⌊β*volumeRadius (m n)⌋₊
    let S:=fun n:ℕ=>trimmedMacroMass (m n) (r n) (t n) (k (m n)) (k (m n)+w (m n))
    have bounded:∀ᶠ n:ℕ in atTop,|leadingArgument (m n) (p n)|≤|x|+1:=
      (arg.abs.eventually (eventually_lt_nhds (lt_add_one |x|))).mono (fun _ z=>z.le)
    have jpos:0<(j:ℝ):=by exact_mod_cast jp
    have j1:1≤(j:ℝ):=by exact_mod_cast jp
    have geom:=area_aperture_window jp bp bs Alo
    have mean:Tendsto (fun n:ℕ=>z (m n)*(siteLaw (p n)).real (S n)) atTop (𝓝 L):=by
      apply trimmed_band_of_ordinary_law_at_scales inf 0 r t (k∘m) (fun n=>k (m n)+w (m n)) Kp.le (half_pos bp) _ (raw m p inf arg)
      filter_upwards [inf.eventually geom,inf.eventually arm,bounded] with n ⟨mp,tp,cover,scale,size⟩ good bd
      refine ⟨mp,tp,cover,scale,?_⟩
      intro v u up ut
      have low:((3*t n:ℕ):ℝ)≤volumeRadius (m n):=size.trans
        ((mul_le_mul_of_nonneg_right ((div_le_one jpos).mpr j1) (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans_eq (one_mul _))
      exact good _ bd v u up ((by exact_mod_cast ut: (u:ℝ)≤(3*t n:ℕ)).trans low)
    filter_upwards [inf.eventually (cost j jp β A bp bs Alo),inf.eventually T.aperture,bounded,Metric.tendsto_nhds.mp mean (1/(j:ℝ)) (one_div_pos.mpr jpos)] with n rawcut ⟨_wp,width,_⟩ bd nearL
    have cap:k (m n)+w (m n)≤2*m n:=by dsimp only [k,w];omega
    have cut:=rawcut (p n) bd (k (m n)) (w (m n)) (Nat.le_add_right ..) cap
    let b:=z (m n)*(siteLaw (p n)).real (S n)
    have clos:|a (m n) (p n)-b|≤err j:=by
      change |z (m n)*_ - z (m n)*_|≤_
      rw [←mul_sub,abs_mul,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
      exact cut
    have diff:|b-L|<1/(j:ℝ):=by simpa only [Real.dist_eq] using nearL
    exact (abs_sub_le (a (m n) (p n)) b L).trans (add_le_add clos diff.le)
  let pa:=fun n:ℕ=>leadingBias n x
  have anchor:Tendsto (fun n:ℕ=>leadingArgument n (pa n)) atTop (𝓝 x):=
    leadingArgument_of_moving_bias tendsto_id tendsto_const_nhds
  obtain ⟨intensity,first⟩:=scalar_limit_of_cofinal_approximations (fun n=>a n (pa n)) err' zero' (fun j jp=>by
    obtain ⟨L,b⟩:=near j jp
    exact ⟨fun _=>L,L,tendsto_const_nhds,b id pa tendsto_id anchor⟩)
  refine ⟨⟨T.start,T.len,T.width,T.pos,T.width_limit,T.aperture.mono (fun _ H=>⟨H.1,H.2.2⟩),intensity,?_⟩⟩
  intro m p inf arg
  apply common_limit_of_scalar_approximations first zero'
  intro j jp
  obtain ⟨L,b⟩:=near j jp
  exact ⟨L,b id pa tendsto_id anchor,b m p inf arg⟩

#print axioms mesoscopic_intensity_from_ordinary_area
end KiwiLean.R404.Triangular.RecordCross
end
