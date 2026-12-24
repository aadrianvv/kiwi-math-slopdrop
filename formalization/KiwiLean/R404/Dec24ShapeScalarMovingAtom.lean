import KiwiLean.R404.Dec24ShapeExactSequence
import KiwiLean.R404.Dec24ShapeScalarCompact

/-! The scalar Stauffer local limit in the radius parametrization along
the *same* exact-shape experiment; the limit is common and positive. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open MeasureTheory Filter Set
open scoped Topology Real

theorem scalar_moving_positive_atom (llt : Shape.ScalarLLT) (lam v:ℝ) (vp:0<v) :
    ∃A>0, ∀s:ShapeExactSequence lam v,
      Tendsto (fun i=>(s.R i)^(armExponent+volumeExponent)*fullVolumeMass (s.p i) (s.n i)) atTop (𝓝 A) := by
  obtain ⟨f,fc,fp,localLimit⟩:=llt
  let α:ℝ:=96/91
  let β:ℝ:=36/91
  have Eα:volumeExponent*α=armExponent+volumeExponent:=by norm_num [volumeExponent,armExponent,α]
  have Eβ:volumeExponent*β=(3/4:ℝ):=by norm_num [volumeExponent,β]
  refine ⟨f (lam*v^β)/v^α,div_pos (fp _) (Real.rpow_pos_of_pos vp _),?_⟩
  intro s
  let z i:=(s.n i:ℝ)/(s.R i)^volumeExponent
  have zlim:Tendsto z atTop (𝓝 v):=s.size
  have big : Tendsto s.n atTop atTop:=by
    apply tendsto_atTop.mpr
    intro N
    have step: Tendsto (fun i=>(v/2)*(s.R i)^volumeExponent) atTop atTop :=
      ((tendsto_rpow_atTop volumeExponent_pos).comp s.large).const_mul_atTop (half_pos vp)
    filter_upwards [zlim.eventually (Ioi_mem_nhds (half_lt_self vp)),step.eventually_ge_atTop (N:ℝ)] with i hi large
    have hh := (lt_div_iff₀ (Real.rpow_pos_of_pos (s.positiveR i) _)).mp hi
    exact_mod_cast large.trans hh.le
  let x i:=((s.p i:ℝ)-1/2)*(s.n i:ℝ)^β
  have xp:Tendsto x atTop (𝓝 (lam*v^β)) := (s.bias.mul (zlim.rpow_const (p:=β) (Or.inl vp.ne'))).congr (by
    intro i
    change ((s.p i:ℝ)-1/2)*(s.R i)^(3/4:ℝ)*(((s.n i:ℝ)/(s.R i)^volumeExponent)^β)=_
    rw [Real.div_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg (s.positiveR i).le _),←Real.rpow_mul (s.positiveR i).le,Eβ]
    dsimp only [x];field_simp [(Real.rpow_pos_of_pos (s.positiveR i) (3/4:ℝ)).ne'])
  let raw i:=(s.n i:ℝ)^(187/91:ℝ)*(fullVolumeMass (s.p i) (s.n i)/(s.n i:ℝ))
  have small : Tendsto (fun i=>raw i-f (x i)) atTop (𝓝 0):=by
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    filter_upwards [big.eventually (localLimit (ε/2) (half_pos ep))] with i h
    simpa only [Real.dist_eq,sub_zero] using (h (s.p i)).trans_lt (half_lt_self ep)
  have conv:Tendsto raw atTop (𝓝 (f (lam*v^β))):=by
    simpa only [Function.comp_apply,zero_add,sub_add_cancel] using small.add ((fc.tendsto _).comp xp)
  refine (conv.div (zlim.rpow_const (p:=α) (Or.inl vp.ne')) (Real.rpow_pos_of_pos vp _).ne').congr' ?_
  filter_upwards [big.eventually_ge_atTop 1] with i hi
  have ni:(0:ℝ)<(s.n i:ℝ):=by exact_mod_cast hi
  change raw i / (z i)^α = _
  dsimp only [raw,z]
  rw [Real.div_rpow ni.le (Real.rpow_nonneg (s.positiveR i).le _),←Real.rpow_mul (s.positiveR i).le,Eα,
    show (187/91:ℝ)=α+1 by norm_num [α],Real.rpow_add ni,Real.rpow_one]
  field_simp [ni.ne',(Real.rpow_pos_of_pos ni α).ne',(Real.rpow_pos_of_pos (s.positiveR i) _).ne']

#print axioms scalar_moving_positive_atom
end KiwiLean.R404.Triangular
end
