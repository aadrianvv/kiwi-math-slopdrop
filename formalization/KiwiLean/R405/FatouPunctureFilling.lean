import KiwiLean.R405.TrueFatouAutomorphism
import Mathlib.Analysis.Complex.Basic

/-! # The finite puncture cannot be a missing point of a periodic Fatou component

The extension need not already be certified univalent at the puncture. Sending
the *entire* neighborhood filter to the spherical neighborhood and continuity
at zero suffice: circles shrinking to the origin give a uniform estimate for
every original iterate at once. The proof uses the actual maximal connected
component of the open equicontinuity locus, not an asserted classification
of periodic Fatou components. -/
namespace KiwiLean.R405.DynamicsCertificate
open Set Filter Function Metric Topology Complex
noncomputable section

theorem extended_rotation_equi {Y:Type*} [MetricSpace Y] (f:Y→Y) (H:ℂ→Y)
    (open0:Filter.map H (𝓝 0)=𝓝 (H 0)) {α:ℂ} (ha:‖α‖=1) {r:ℝ} (hr:0<r)
    (rel:∀z∈ball (0:ℂ) r,f (H z)=H (α*z)) : H 0∈equiLocus f := by
  have invariant (z:ℂ) (n:ℕ) : ‖α^n*z‖=‖z‖ := by simp [ha]
  have itr (n:ℕ) (z:ℂ) (hz:z∈ball (0:ℂ) r):f^[n] (H z)=H (α^n*z) := by
    induction n with
    | zero=>simp
    | succ n ih =>
      rw [iterate_succ_apply',ih,rel _ (by simpa only [mem_ball_zero_iff,invariant] using hz),pow_succ']
      rw [mul_assoc]
  apply Metric.equicontinuousAt_iff_right.mpr
  intro ε he
  rw [←open0]
  have good : ∀ᶠ z in 𝓝 (0:ℂ), dist (H z) (H 0)<ε :=
    open0.le (Metric.ball_mem_nhds (H 0) he)
  obtain ⟨δ,hd,hδ⟩:=Metric.mem_nhds_iff.mp good
  change ∀ᶠ z in 𝓝 (0:ℂ),∀i:ℕ,dist (f^[i] (H 0)) (f^[i] (H z))<ε
  filter_upwards [Metric.ball_mem_nhds (0:ℂ) (lt_min hr hd)] with z hz
  have hnorm:‖z‖<min r δ:=mem_ball_zero_iff.mp hz
  intro i
  rw [itr i 0 (mem_ball_self hr),itr i z (mem_ball_zero_iff.mpr (lt_of_lt_of_le hnorm (min_le_left _ _))),mul_zero,dist_comm]
  exact hδ (mem_ball_zero_iff.mpr ((invariant z i).symm ▸ (hnorm.trans_le (min_le_right _ _))))

theorem no_punctured_rotation_component {Y:Type*} [MetricSpace Y] {f:Y→Y} {b:Y}
    (hb:b∈interior (equiLocus f)) (H:ℂ→Y) (open0:Filter.map H (𝓝 0)=𝓝 (H 0))
    {α:ℂ} (ha:‖α‖=1) {r:ℝ} (hr:0<r) (rot:∀z∈ball (0:ℂ) r,f (H z)=H (α*z))
        (nearV:∀ᶠ z in 𝓝[≠] (0:ℂ),H z∈connectedComponentIn (interior (equiLocus f)) b)
    (inv:Y→ℂ) (ci:ContinuousOn inv (connectedComponentIn (interior (equiLocus f)) b))
    (ne:∀y∈connectedComponentIn (interior (equiLocus f)) b,inv y≠0)
    (back:∀ᶠ z in 𝓝[≠] (0:ℂ),inv (H z)=z) : False := by
  let E:=interior (equiLocus f)
  let V:=connectedComponentIn E b
  have hc : Tendsto H (𝓝[≠] (0:ℂ)) (𝓝 (H 0)):=(show Tendsto H (𝓝 (0:ℂ)) (𝓝 (H 0)) from open0.le).mono_left nhdsWithin_le_nhds
  have center : H 0∈equiLocus f:= extended_rotation_equi f H open0 ha hr rot
  have sub : V⊆E := connectedComponentIn_subset _ _
  have fill : ∀ᶠ y in 𝓝 (H 0),y∈equiLocus f := by
    rw [←open0]
    change ∀ᶠ z in 𝓝 (0:ℂ),H z∈equiLocus f
    rw [←nhdsNE_sup_pure (0:ℂ),Filter.eventually_sup]
    exact ⟨nearV.mono (fun _ hz=>interior_subset (s:=equiLocus f) (sub hz)),by simpa using center⟩
  have inF : H 0∈E := mem_interior_iff_mem_nhds.mpr fill
  have adheres:H 0∈closure V:=mem_closure_of_tendsto hc nearV
  have conn:IsPreconnected (insert (H 0) V) := (isPreconnected_connectedComponentIn :
    IsPreconnected (connectedComponentIn E b)).subset_closure (subset_insert _ _) (insert_subset adheres subset_closure)
  have atV:H 0∈V:=conn.subset_connectedComponentIn (mem_insert_of_mem _ (mem_connectedComponentIn hb))
    (insert_subset inF sub) (mem_insert _ _)
  have lim:Tendsto (inv ∘ H) (𝓝[≠] (0:ℂ)) (𝓝 (inv (H 0))) :=
    (ci _ atV).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within H hc nearV)
  have zero : Tendsto (inv ∘ H) (𝓝[≠] (0:ℂ)) (𝓝 0) := (show Tendsto (fun z:ℂ=>z) (𝓝[≠] (0:ℂ)) (𝓝 (0:ℂ)) from tendsto_id.mono_left nhdsWithin_le_nhds).congr' (back.mono (fun _ hx=>hx.symm))
  exact ne _ atV (tendsto_nhds_unique lim zero)

#print axioms extended_rotation_equi
#print axioms no_punctured_rotation_component
end
end KiwiLean.R405.DynamicsCertificate