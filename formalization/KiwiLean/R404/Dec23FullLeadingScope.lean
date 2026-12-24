import KiwiLean.R404.Dec23LeadingRankedReduction
import KiwiLean.R404.Dec23LeadingRegularity

/-! R404 lead (1), including continuity, strict positivity, smoothness
off zero, compact relative error, and all-polynomially weighted uniform
absolute error for the actual lattice cluster-number q_p(n)/n. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real MeasureTheory KiwiLean.R398.Arm
open scoped ENNReal Topology ContDiff

def FullLeadingRankedConclusion:Prop:=
    ∃F:ℝ→ℝ,∃cV:ℝ, Continuous F ∧ (∀x,0<F x) ∧ (∀x:ℝ,x≠0→ContDiffAt ℝ ∞ F x) ∧ 0<cV ∧ F 0=(5/91:ℝ)*cV ∧
    Tendsto (fun n:ℕ=>(n:ℝ)^(5/91:ℝ)*finiteClusterVolumeTail critical n) atTop (𝓝 cV) ∧
    (∀I:Set ℝ,IsCompact I→∀ε:ℝ,0<ε→∀ᶠ n:ℕ in atTop,∀p:Icc (0:ℝ) 1,leadingArgument n p∈I→
      |(n:ℝ)^(187/91:ℝ)*(fullVolumeMass p n/(n:ℝ))/F (leadingArgument n p)-1|≤ε) ∧
    (∀H:ℝ,0≤H→∀ε:ℝ,0<ε→∀ᶠ n:ℕ in atTop,∀p:Icc (0:ℝ) 1,
      (1+|leadingArgument n p|)^H*|(n:ℝ)^(187/91:ℝ)*(fullVolumeMass p n/(n:ℝ))-F (leadingArgument n p)|≤ε)

/-- The extra regularity costs only the all-j local upper at |lambda|=1.
The existence or convergence of any derivative profile is not needed. -/
theorem full_leading_of_two_ray_bounds (lead:LeadingRankedConclusion)
    (bounds:∀j:ℕ,∀u:ℝ,0<u→UniformLocalUpper 1 j u):FullLeadingRankedConclusion:=by
  obtain ⟨F,cV,cont,pos,cvp,at0,tail,compact,global⟩:=lead
  have paths (x:ℝ)(m:ℕ→ℕ)(p:ℕ→Icc (0:ℝ) 1)(mg:Tendsto m atTop atTop)
      (arg:Tendsto (fun n=>leadingArgument (m n) (p n)) atTop (𝓝 x)):
      Tendsto (fun n=>leadingAtom (m n) (p n)) atTop (𝓝 (F x)):=by
    have err:Tendsto (fun n=>|leadingAtom (m n) (p n)-F (leadingArgument (m n) (p n))|) atTop (𝓝 0):=by
      apply tendsto_order.mpr
      refine ⟨fun z hz=>Eventually.of_forall (fun n=>hz.trans_le (abs_nonneg _)),?_⟩
      intro z zp
      filter_upwards [mg.eventually (global 0 le_rfl (z/2) (half_pos zp)),mg.eventually_gt_atTop 0] with n H mn
      have A:=H (p n)
      rw [Real.rpow_zero,one_mul,leading_cluster_number_eq mn] at A
      exact A.trans_lt (half_lt_self zp)
    apply (cont.continuousAt.tendsto.comp arg).congr_dist
    simpa only [Function.comp_apply,Real.dist_eq,abs_sub_comm (F _)] using err
  have plus:=smooth_volume_ray 1 paths (by simpa only [abs_one] using bounds)
  have minus:=smooth_volume_ray (-1) paths (by simpa only [abs_neg,abs_one] using bounds)
  exact ⟨F,cV,cont,pos,fun x nx=>smooth_leading_from_two_rays plus minus nx,cvp,at0,tail,compact,global⟩

theorem full_leading_from_physical_bands (upper:∀Λ:ℝ,0≤Λ→UniformLocalUpper Λ 1 1)
    (bounds:∀j:ℕ,∀u:ℝ,0<u→UniformLocalUpper 1 j u)
    (bands:∀x:ℝ,∀h:ℕ,0<h→Nonempty (MesoscopicMassLaw x h))
    (records:PositiveRecordInputs)(exterior:LeadingExteriorPowers):FullLeadingRankedConclusion:=
  full_leading_of_two_ray_bounds (leading_ranked_of_physical_bands upper bands records exterior) bounds

#print axioms full_leading_of_two_ray_bounds
#print axioms full_leading_from_physical_bands
end KiwiLean.R404.Triangular.RecordCross
end
