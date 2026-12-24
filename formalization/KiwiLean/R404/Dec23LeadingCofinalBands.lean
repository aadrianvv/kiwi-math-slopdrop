import KiwiLean.R404.Dec23LeadingBias
import KiwiLean.R404.Dec23CofinalMetric

/-! A leading-only route to the compact nearcritical local limit. It needs
one cofinal sequence of (possibly shifted) fixed positive-width
macroscopic volume tests at every tilt. Their cumulative masses are actual
Bernoulli event probabilities, never point masses or normalized cluster-root
densities. Continuity and compact uniformity are conclusions. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real MeasureTheory
open scoped ENNReal Topology Classical BigOperators

/-- Two nearby macroscopic area levels and their unconditioned Bernoulli
intensity. Endpoints may be chosen at continuity levels for each x,h. -/
structure MesoscopicMassLaw (x:ℝ) (h:ℕ) where
  start : ℕ→ℕ
  len : ℕ→ℕ
  width : ℝ
  pos : 0<width
  width_limit : Tendsto (fun n:ℕ=>(len n:ℝ)/(n:ℝ)) atTop (𝓝 width)
  aperture : ∀ᶠ n:ℕ in atTop,0<len n ∧ (((start n+len n:ℕ):ℝ)/(n:ℝ))≤1/(h:ℝ)
  intensity : ℝ
  law : ∀(m:ℕ→ℕ)(p:ℕ→Icc (0:ℝ) 1),Tendsto m atTop atTop →
     Tendsto (fun n=>leadingArgument (m n) (p n)) atTop (𝓝 x) →
     Tendsto (fun n=>(m n:ℝ)^(5/91:ℝ)*(siteLaw (p n)).real
       (volumeCardinalInterval (m n+start (m n)) (len (m n)))) atTop (𝓝 intensity)

theorem MesoscopicMassLaw.average {x:ℝ} {h:ℕ} (T:MesoscopicMassLaw x h)
    {m:ℕ→ℕ} {p:ℕ→Icc (0:ℝ) 1} (inf:Tendsto m atTop atTop)
    (arg:Tendsto (fun n=>leadingArgument (m n) (p n)) atTop (𝓝 x)):
    Tendsto (fun n=>leadingBand (m n) (T.start (m n)) (T.len (m n)) (p n)) atTop (𝓝 (T.intensity/T.width)):=by
  apply ((T.law m p inf arg).div (T.width_limit.comp inf) T.pos.ne').congr'
  filter_upwards [inf.eventually_gt_atTop 0,inf.eventually T.aperture] with n nn ⟨hl,_⟩
  have mp:0<(m n:ℝ):=by exact_mod_cast nn
  have lp:0<(T.len (m n):ℝ):=by exact_mod_cast hl
  have e:(m n:ℝ)^(5/91:ℝ)*(m n:ℝ)=(m n:ℝ)^(96/91:ℝ):=by rw [←Real.rpow_add_one mp.ne'];norm_num
  change _ / ((T.len (m n):ℝ)/(m n:ℝ))=_
  dsimp only [leadingBand]
  rw [←e]
  field_simp [mp.ne',lp.ne']

/-- One spatial Fisher bound, no limits of differences of any order: every
moving choice of p with the same limiting tilt has the same point limit. -/
theorem leading_limit_at_argument {x:ℝ} (upper:UniformLocalUpper (|x|+1) 1 1)
    (data:∀h:ℕ,0<h→Nonempty (MesoscopicMassLaw x h)):
    ∃y:ℝ,∀(m:ℕ→ℕ)(p:ℕ→Icc (0:ℝ) 1), Tendsto m atTop atTop →
       Tendsto (fun n=>leadingArgument (m n) (p n)) atTop (𝓝 x) →
       Tendsto (fun n=>leadingAtom (m n) (p n)) atTop (𝓝 y):=by
  classical
  obtain ⟨B,hB,four⟩:=leading_band_error_uniform upper
  let err:=fun h:ℕ=>(B+1)/(h:ℝ)
  have zero:Tendsto err atTop (𝓝 0):=by
    simpa only [err,Function.comp_apply,div_eq_mul_inv,mul_zero] using (((tendsto_inv_atTop_zero: Tendsto (fun r:ℝ=>r⁻¹) atTop (𝓝 0)).comp tendsto_natCast_atTop_atTop).const_mul (B+1))
  let a:=fun n:ℕ=>leadingAtom n (leadingBias n x)
  have anchor:Tendsto (fun n:ℕ=>leadingArgument n (leadingBias n x)) atTop (𝓝 x):=
    leadingArgument_of_moving_bias tendsto_id tendsto_const_nhds
  have approx {h:ℕ} (hp:0<h) (T:MesoscopicMassLaw x h) (m:ℕ→ℕ)(p:ℕ→Icc (0:ℝ) 1)
      (inf:Tendsto m atTop atTop) (arg:Tendsto (fun n=>leadingArgument (m n) (p n)) atTop (𝓝 x)):
      ∀ᶠ n:ℕ in atTop,|leadingAtom (m n) (p n)-T.intensity/T.width|≤err h:=by
    have hr:0<(h:ℝ):=by exact_mod_cast hp
    have near:∀ᶠ n:ℕ in atTop,|leadingArgument (m n) (p n)|≤|x|+1:=
      (arg.abs.eventually (eventually_lt_nhds (lt_add_one |x|))).mono (fun _ z=>z.le)
    filter_upwards [inf.eventually four,inf.eventually T.aperture,near,Metric.tendsto_nhds.mp (T.average inf arg) (1/(h:ℝ)) (one_div_pos.mpr hr)] with n rowBound ⟨lp,wide⟩ small avg
    let j:=m n
    let f:=leadingBand j (T.start j) (T.len j) (p n)
    have one:|f-leadingAtom j (p n)|≤B/(h:ℝ):=by
      have U:=rowBound (p n) small (T.start j) (T.len j) lp
      rw [mul_div_assoc] at U
      exact U.trans ((mul_le_mul_of_nonneg_left wide hB).trans_eq (by ring))
    change |leadingAtom j (p n)-T.intensity/T.width|≤(B+1)/(h:ℝ)
    have H:=abs_sub_le (leadingAtom j (p n)) f (T.intensity/T.width)
    rw [abs_sub_comm (leadingAtom j (p n)) f] at H
    change dist f (T.intensity/T.width)<_ at avg
    rw [Real.dist_eq] at avg
    calc _ ≤ B/(h:ℝ)+1/(h:ℝ):=H.trans (add_le_add one avg.le)
         _ = _ := by ring
  obtain ⟨y,conv⟩:=scalar_limit_of_cofinal_approximations a err zero (fun h hp=>by
    let T:MesoscopicMassLaw x h:=(data h hp).some
    exact ⟨fun _=>T.intensity/T.width,_,tendsto_const_nhds,approx hp T id (fun n=>leadingBias n x) tendsto_id anchor⟩)
  refine ⟨y,?_⟩
  intro m p inf arg
  apply common_limit_of_scalar_approximations conv zero
  intro h hp
  let T:MesoscopicMassLaw x h:=(data h hp).some
  exact ⟨T.intensity/T.width,approx hp T id (fun n=>leadingBias n x) tendsto_id anchor,approx hp T m p inf arg⟩

theorem compact_leading_of_ordinary_band_laws
    (upper:∀Λ:ℝ,0≤Λ→UniformLocalUpper Λ 1 1)
    (data:∀x:ℝ,∀h:ℕ,0<h→Nonempty (MesoscopicMassLaw x h)):
    ∃F:ℝ→ℝ, Continuous F ∧ (∀x,0≤F x) ∧
    (∀x (m:ℕ→ℕ)(p:ℕ→Icc (0:ℝ) 1),Tendsto m atTop atTop →
       Tendsto (fun n=>leadingArgument (m n) (p n)) atTop (𝓝 x) →
       Tendsto (fun n=>leadingAtom (m n) (p n)) atTop (𝓝 (F x))) ∧
    ∀I:Set ℝ, IsCompact I → ∀ε:ℝ,0<ε→ ∀ᶠ n:ℕ in atTop,
       ∀p:Icc (0:ℝ) 1,leadingArgument n p∈I→|leadingAtom n p-F (leadingArgument n p)|<ε:=by
  choose F HF using (fun x:ℝ=>leading_limit_at_argument (upper _ (by positivity)) (data x))
  let fn:=fun n:ℕ=>fun x:ℝ=>leadingAtom n (leadingBias n x)
  have mv (m:ℕ→ℕ)(v:ℕ→ℝ)(x:ℝ)(mg:Tendsto m atTop atTop)(vt:Tendsto v atTop (𝓝 x)):
      Tendsto (fun n=>fn (m n) (v n)) atTop (𝓝 (F x)):=
    HF x m (fun n=>leadingBias (m n) (v n)) mg (leadingArgument_of_moving_bias mg vt)
  refine ⟨F,continuous_of_moving_parameter fn F mv,?_,HF,?_⟩
  · intro x
    exact le_of_tendsto_of_tendsto tendsto_const_nhds (mv id (fun _=>x) x tendsto_id tendsto_const_nhds)
      (Eventually.of_forall (fun n=>mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) measureReal_nonneg))
  · intro I comp ε ep
    have un:=Metric.tendstoUniformlyOn_iff.mp (uniformOn_compact_of_moving_parameter fn F mv comp) ε ep
    filter_upwards [un,eventually_gt_atTop (0:ℕ)] with n all np p arg
    have H:=all (leadingArgument n p) arg
    change dist (F (leadingArgument n p)) (leadingAtom n (leadingBias n (leadingArgument n p)))<ε at H
    simpa only [leadingBias_argument np,dist_comm (F (leadingArgument n p)),Real.dist_eq] using H

#print axioms MesoscopicMassLaw.average
#print axioms leading_limit_at_argument
#print axioms compact_leading_of_ordinary_band_laws
end KiwiLean.R404.Triangular.RecordCross
end
