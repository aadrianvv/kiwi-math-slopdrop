import KiwiLean.R033.PhysicalNearTighten
import KiwiLean.R033.ContinuumMargin
/-! An arbitrary moving cut can have its entire far side separated from a
soft Kac barrier at exponentially small relative cost. This is measured
against actual finite-window rare survival, uniformly in the cut and degree. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.Gauss
open scoped ENNReal Topology

def radialShave (s η δ:ℝ)(f:ℝ→ℝ)(t:ℝ):ℝ:=f t-δ*exp (-η*|t-s|)

theorem radialShave_cont (s η δ:ℝ){f:ℝ→ℝ}(cf:Continuous f):Continuous (radialShave s η δ f):=by
  unfold radialShave; fun_prop

theorem finite_window_radial_shave {η:ℝ}(ep:0<η):
    ∃C:ℝ,0≤C ∧ ∀{a b:ℝ},0<a→2*a≤b→∀(Q:PathLaw (windowKernel a b))
    (S:Set ℝ),S.Nonempty→(∀t∈S,a≤exp t∧exp t≤b)→
    ∀(f:ℝ→ℝ),Continuous f→(∀t∈S,0≤f t)→∀s δ:ℝ,δ∈Set.Icc 0 1→
    exp (-C*δ)*Q.μ.real (below Q.X S f)≤Q.μ.real (below Q.X S (radialShave s η δ f)):=by
  obtain ⟨L,lp,T⟩:=physical_near_tighten
  let r:=exp (-η)
  have rp:0≤r:=(exp_pos _).le
  have r1:r<1:=exp_lt_one_iff.mpr (neg_lt_zero.mpr ep)
  refine ⟨L*(1-r)⁻¹,mul_nonneg lp (inv_nonneg.mpr (sub_nonneg.mpr r1.le)),?_⟩
  intro a b ap ab Q S ne ran f cf fp s δ d
  let _ := ne.to_subtype
  obtain ⟨u,hu⟩:=TopologicalSpace.exists_dense_seq (↥S)
  let t:=fun i:ℕ=>(u i:ℝ)
  let e:=fun i:ℕ=>δ*r^i
  have E:HasSum e (δ*(1-r)⁻¹):=(hasSum_geometric_of_lt_one rp r1).mul_left δ
  have c(i:ℕ):e i∈Set.Icc 0 1:=⟨mul_nonneg d.1 (pow_nonneg rp _),(mul_le_of_le_one_right d.1 (pow_le_one₀ rp r1.le)).trans d.2⟩
  have P:=T ap ab Q t (f∘t) s s e c E.summable (fun i=>ran _ (u i).2) (fun i=>fp _ (u i).2)
  rw [E.tsum_eq] at P
  rw [below_in_dense_tests Q S u hu f cf,below_in_dense_tests Q S u hu _ (radialShave_cont s η δ cf)]
  have equality: -(L*(1-r)⁻¹)*δ= -L*(δ*(1-r)⁻¹):=by ring
  rw [equality]
  apply P.trans (measureReal_mono ?_ (measure_ne_top Q.μ _))
  intro z hz i
  have h:=hz i
  simp only [nearZone,min_self,Function.comp_apply] at h
  exact h.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left (zone_wall_upper ep.le s (t i)) d.1) _)

theorem far_shave_dominates {η δ κ J s t:ℝ}(ep:0<η)(kp:0≤κ)
    (dj:κ*exp (-η*J)≤δ)(far:J≤|t-s|)(f:ℝ→ℝ):
    radialShave s η δ f t≤f t-κ*exp (-(2*η)*|t-s|):=by
  apply sub_le_sub_left
  rw [show -(2*η)*|t-s|=(-η*|t-s|)+(-η*|t-s|) by ring,exp_add,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  exact (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonpos_left far (neg_nonpos.mpr ep.le))) kp).trans dj
#print axioms finite_window_radial_shave
#print axioms far_shave_dominates
end KiwiLean.R033
