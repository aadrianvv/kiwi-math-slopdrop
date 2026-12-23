import KiwiLean.R404.Dec23PhysicalTentSqueeze
import KiwiLean.R404.Dec23OrdinaryTentMean
import KiwiLean.R404.Dec23LeadingCofinalBands

/-! The leading atom follows from the actual scalar means of bounded continuous cluster-area tents. No hard interval law or continuum endpoint atomlessness is an input. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real MeasureTheory
open scoped ENNReal Topology Classical BigOperators

theorem physical_tent_aperture {h:ℕ}(hp:0<h):
    ∀ᶠ n:ℕ in atTop,0<physicalTentWidth n (positiveTentWidth h) ∧
     (((2*physicalTentWidth n (positiveTentWidth h)+1:ℕ):ℝ)/(n:ℝ))≤1/(h:ℝ):=by
  let v:=positiveTentWidth h
  have hr:0<(h:ℝ):=Nat.cast_pos.mpr hp
  have vp:0<v:=by dsimp only [v,positiveTentWidth];positivity
  filter_upwards [physical_width_positive vp,eventually_ge_atTop (2*h)] with n wp big
  have pos:0<(n:ℝ):=Nat.cast_pos.mpr (by omega)
  have two:2*(h:ℝ)≤n:=by exact_mod_cast big
  have floor:(physicalTentWidth n v:ℝ)≤(n:ℝ)*v:=Nat.floor_le (mul_nonneg pos.le vp.le)
  have tall:1≤(n:ℝ)/(2*(h:ℝ)):=(one_le_div (by positivity)).mpr two
  refine ⟨wp,(div_le_iff₀ pos).mpr ?_⟩
  push_cast
  calc 2*(physicalTentWidth n v:ℝ)+1≤2*((n:ℝ)*v)+(n:ℝ)/(2*(h:ℝ)):=by linarith only [floor,tall]
       _ = (1/(h:ℝ))*(n:ℝ):=by dsimp only [v,positiveTentWidth];field_simp [hr.ne'];ring

theorem leading_limit_from_tent_means {x:ℝ} (upper:UniformLocalUpper (|x|+1) 1 1)
    (data:∀h:ℕ,0<h→Nonempty (OrdinaryTentMean x h)):
    ∃y:ℝ,∀(m:ℕ→ℕ)(p:ℕ→Icc (0:ℝ) 1), Tendsto m atTop atTop →
       Tendsto (fun n=>leadingArgument (m n) (p n)) atTop (𝓝 x) →
       Tendsto (fun n=>leadingAtom (m n) (p n)) atTop (𝓝 y):=by
  classical
  obtain ⟨B,hB,four⟩:=physical_tent_error upper
  let err:=fun h:ℕ=>(B+1)/(h:ℝ)
  have zero:Tendsto err atTop (𝓝 0):=by
    simpa only [err,Function.comp_apply,div_eq_mul_inv,mul_zero] using (((tendsto_inv_atTop_zero: Tendsto (fun r:ℝ=>r⁻¹) atTop (𝓝 0)).comp tendsto_natCast_atTop_atTop).const_mul (B+1))
  let a:=fun n:ℕ=>leadingAtom n (leadingBias n x)
  have anchor:Tendsto (fun n:ℕ=>leadingArgument n (leadingBias n x)) atTop (𝓝 x):=
    leadingArgument_of_moving_bias tendsto_id tendsto_const_nhds
  have approx {h:ℕ} (hp:0<h) (T:OrdinaryTentMean x h) (m:ℕ→ℕ)(p:ℕ→Icc (0:ℝ) 1)
      (inf:Tendsto m atTop atTop) (arg:Tendsto (fun n=>leadingArgument (m n) (p n)) atTop (𝓝 x)):
      ∀ᶠ n:ℕ in atTop,|leadingAtom (m n) (p n)-T.intensity/positiveTentWidth h|≤err h:=by
    have hr:0<(h:ℝ):=by exact_mod_cast hp
    have near:∀ᶠ n:ℕ in atTop,|leadingArgument (m n) (p n)|≤|x|+1:=
      (arg.abs.eventually (eventually_lt_nhds (lt_add_one |x|))).mono (fun _ z=>z.le)
    filter_upwards [inf.eventually four,inf.eventually (physical_tent_aperture hp),near,
      Metric.tendsto_nhds.mp (T.lattice hp m p inf arg) (1/(h:ℝ)) (one_div_pos.mpr hr)] with n rowBound ⟨lp,wide⟩ small avg
    let j:=m n
    let w:=physicalTentWidth j (positiveTentWidth h)
    let f:=(j:ℝ)^(96/91:ℝ)*tentPacket j w (p n)/(w:ℝ)
    have one:|f-leadingAtom j (p n)|≤B/(h:ℝ):=by
      have U:=rowBound (p n) small w lp
      calc _ ≤ B*((2*w+1:ℕ):ℝ)/(m n:ℝ):=U
           _ = B*(((2*w+1:ℕ):ℝ)/(m n:ℝ)):=mul_div_assoc ..
           _ ≤ B*(1/(h:ℝ)):=mul_le_mul_of_nonneg_left wide hB
           _ = _:=by ring
    change |leadingAtom j (p n)-T.intensity/positiveTentWidth h|≤(B+1)/(h:ℝ)
    have H:=abs_sub_le (leadingAtom j (p n)) f (T.intensity/positiveTentWidth h)
    rw [abs_sub_comm (leadingAtom j (p n)) f] at H
    change dist f (T.intensity/positiveTentWidth h)<_ at avg
    rw [Real.dist_eq] at avg
    calc _ ≤ B/(h:ℝ)+1/(h:ℝ):=H.trans (add_le_add one avg.le)
         _ = _ := by ring
  obtain ⟨y,conv⟩:=scalar_limit_of_cofinal_approximations a err zero (fun h hp=>by
    let T:OrdinaryTentMean x h:=(data h hp).some
    exact ⟨fun _=>T.intensity/positiveTentWidth h,_,tendsto_const_nhds,approx hp T id (fun n=>leadingBias n x) tendsto_id anchor⟩)
  refine ⟨y,?_⟩
  intro m p inf arg
  apply common_limit_of_scalar_approximations conv zero
  intro h hp
  let T:OrdinaryTentMean x h:=(data h hp).some
  exact ⟨T.intensity/positiveTentWidth h,approx hp T id (fun n=>leadingBias n x) tendsto_id anchor,approx hp T m p inf arg⟩

theorem compact_leading_from_tent_means
    (upper:∀Λ:ℝ,0≤Λ→UniformLocalUpper Λ 1 1)
    (data:∀x:ℝ,∀h:ℕ,0<h→Nonempty (OrdinaryTentMean x h)):
    ∃F:ℝ→ℝ, Continuous F ∧ (∀x,0≤F x) ∧
    (∀x (m:ℕ→ℕ)(p:ℕ→Icc (0:ℝ) 1),Tendsto m atTop atTop →
       Tendsto (fun n=>leadingArgument (m n) (p n)) atTop (𝓝 x) →
       Tendsto (fun n=>leadingAtom (m n) (p n)) atTop (𝓝 (F x))) ∧
    ∀I:Set ℝ, IsCompact I → ∀ε:ℝ,0<ε→ ∀ᶠ n:ℕ in atTop,
       ∀p:Icc (0:ℝ) 1,leadingArgument n p∈I→|leadingAtom n p-F (leadingArgument n p)|<ε:=by
  choose F HF using (fun x:ℝ=>leading_limit_from_tent_means (upper _ (by positivity)) (data x))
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

#print axioms physical_tent_aperture
#print axioms leading_limit_from_tent_means
#print axioms compact_leading_from_tent_means
end KiwiLean.R404.Triangular.RecordCross
end
