import KiwiLean.R405.RamifiedHolomorphicDescent
import Mathlib.Geometry.Manifold.IsManifold.Basic

/-! # A genuine analytic manifold from possibly ramified common sheet parameters
A chart transition must be holomorphic on its *entire* open overlap, not just
outside a finite singular set. At each point one may use any one original
parametrizing sheet common to both chart readings. Its derivative may vanish;
the only requirement is that its holomorphic coordinate is nonconstant as a
germ, which is exactly what the primitive open parameter guarantees. -/
namespace KiwiLean.R405
open Set Filter Function Topology
open scoped Manifold ContDiff

theorem analytic_read_reflects {d H:ℂ→ℂ} (hd:AnalyticAt ℂ d 0)
    (hnc:¬∀ᶠ z in 𝓝 (0:ℂ),d z=d 0)
    (hh:AnalyticAt ℂ (H ∘ d) 0) : AnalyticAt ℂ H (d 0) := by
  let D := fun z:ℂ => d z-d 0
  have ha : AnalyticAt ℂ D 0 := hd.fun_sub analyticAt_const
  have nz : ¬∀ᶠ z in 𝓝 (0:ℂ),D z=0 := fun h => hnc (h.mono fun _ eq => sub_eq_zero.mp eq)
  obtain ⟨b,u,_,hb,hu,_,hu0,_,hud,_,_,hp⟩ := centered_monomial_coordinate ha (sub_self _) nz
  let T := fun s:ℂ => H (s+d 0)
  have read : AnalyticAt ℂ (fun z => T ((u z)^b)) 0 := by
    apply hh.congr
    filter_upwards [hp] with z h
    change H (d z)=H ((u z)^b+d 0)
    rw [← h,show D z=d z-d 0 from rfl,sub_add_cancel]
  have HT := analytic_of_ramified_read hb hu hud hu0 read
  have H0 : AnalyticAt ℂ T (d 0-d 0) := by simpa using HT
  have G : AnalyticAt ℂ (T ∘ (fun z:ℂ => z-d 0)) (d 0) := AnalyticAt.comp (f := fun z:ℂ => z-d 0) H0 (by fun_prop)
  simpa only [Function.comp_def,T,sub_add_cancel] using G

theorem common_sheet_analytic_manifold {X:Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (p:X→ℂ→X) (pc:∀ x,p x 0=x) (hp:∀ x,Tendsto (p x) (𝓝 0) (𝓝 x))
    (reads:∀ (e:OpenPartialHomeomorph X ℂ), e∈atlas ℂ X → ∀x∈e.source,
      AnalyticAt ℂ (e ∘ p x) 0 ∧ ¬∀ᶠ z in 𝓝 (0:ℂ),e (p x z)=e x) :
    IsManifold 𝓘(ℂ) ω X := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  simp only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Function.comp_id,Function.id_comp,
    Set.preimage_id,Set.range_id,Set.inter_univ]
  intro z hz
  change z ∈ e.target ∩ e.symm ⁻¹' e'.source at hz
  let x := e.symm z
  have hx : x∈e.source := e.map_target hz.1
  have hx' : x∈e'.source := hz.2
  let d := e ∘ p x
  let t := e' ∘ e.symm
  have dn : ¬∀ᶠ w in 𝓝 (0:ℂ),d w=d 0 := by
    simpa only [d,Function.comp_apply,pc] using (reads e he x hx).2
  have H : AnalyticAt ℂ (t ∘ d) 0 := by
    apply (reads e' he' x hx').1.congr
    filter_upwards [(hp x).eventually (e.open_source.mem_nhds hx)] with w hw
    change e' (p x w)=e' (e.symm (e (p x w)))
    rw [e.left_inv hw]
  have hh := analytic_read_reflects (reads e he x hx).1 dn H
  have dz : d 0=z := by change e (p x 0)=z;rw [pc];exact e.right_inv hz.1
  change AnalyticAt ℂ t (d 0) at hh
  rw [dz] at hh
  exact hh.contDiffAt.contDiffWithinAt

#print axioms analytic_read_reflects
#print axioms common_sheet_analytic_manifold
end KiwiLean.R405
