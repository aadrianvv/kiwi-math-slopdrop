import KiwiLean.R405.IntrinsicSurfaceReads
import Mathlib.Geometry.Manifold.Diffeomorph

/-! # The retained map of the *actual* marked Fatou component is biholomorphic
No analytic inverse, analytic limits, or target-side chart continuation are
assumed. The inclusion of the open submanifold reflects complex analyticity.
-/
namespace KiwiLean.R405.DynamicsCertificate
open Set Filter Function Topology
open scoped Manifold ContDiff
noncomputable section

variable {X Y:Type*} [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace ℂ X] [ChartedSpace ℂ Y]

theorem open_range_analytic_iff (U:TopologicalSpace.Opens Y) (F:X→U) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (Subtype.val ∘ F) ↔ ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω F := by
  have H (x:X) : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (Subtype.val ∘ F) x ↔ ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω F x :=
    ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff ..
  exact ⟨fun h x => (H x).mp (h x),fun h x => (H x).mpr (h x)⟩

variable {Z:Type*} [MetricSpace Z] [CompactSpace Z] [SecondCountableTopology Z]
  [LocallyConnectedSpace Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z]

def trueFatouOpen (f:C(Z,Z)) (x:Z) : TopologicalSpace.Opens Z :=
  ⟨connectedComponentIn (interior (equiLocus f)) x, isOpen_interior.connectedComponentIn⟩

/-- Biholomorphism, a subsequence of actual ambient powers tending to
identity, and a subsequence of actual powers tending to its analytic inverse. -/
theorem actual_component_biholomorphism (f:C(Z,Z)) (fo:IsOpenMap f)
    (hf:ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω f) {K:Set Z} (kc:IsPreconnected K) (kk:IsCompact K)
    (ki:K.Infinite) {x:Z} (hx:x∈K) (onto:f '' K=K)
    (localNormal:∀ a∈K,∃ U∈𝓝 a,∀ seq:ℕ→ℕ, ∃ φ:ℕ→ℕ,StrictMono φ ∧ ∃ g:Z→Z,
      TendstoLocallyUniformlyOn (fun n => (iterMap f (seq (φ n)):Z→Z)) g atTop U) :
    let V := trueFatouOpen f x
    ∃ (B : Diffeomorph 𝓘(ℂ) 𝓘(ℂ) V V ω) (F:C(V,V)) (G:C(V,V)),
      (∀z:V,(B z:Z)=f z) ∧ (∀z:V,F z=B z) ∧ (∀z:V,G z=B.symm z) ∧
      (∃ m:ℕ→ℕ,Tendsto m atTop atTop ∧ Tendsto (fun n => iterMap F (m n)) atTop (𝓝 (ContinuousMap.id V))) ∧
      ∃ v:ℕ→ℕ,Tendsto v atTop atTop ∧ Tendsto (fun n => iterMap F (v n)) atTop (𝓝 G) := by
  let V := trueFatouOpen f x
  have iv : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (Subtype.val:V→Z) := contMDiff_subtype_val
  have allH (n:ℕ) : HolomorphicReads (manifoldSources V) (manifoldTargets Z) (fun y:V => f^[n] (y:Z)) :=
    manifold_holomorphic_reads ((hf.iterate n).comp iv)
  obtain ⟨pres,recurs,v,G,hv,lim,hG,left,right⟩ := actual_marked_component_recurrence f fo kc kk ki hx onto
    localNormal (manifoldSources V) (manifoldTargets Z) allH
  let F : C(V,V) := retainedComponentMap f pres
  let Gv:C(V,V):=G
  have gr : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (Subtype.val ∘ (Gv:V→V)) :=
    manifold_reads_genuine (X:=↥V) (Y:=Z) (f:=Subtype.val ∘ (Gv:V→V))
      (continuous_subtype_val.comp Gv.continuous) hG
  let B : Diffeomorph 𝓘(ℂ) 𝓘(ℂ) V V ω := {
    toFun := F
    invFun := Gv
    left_inv := fun z => DFunLike.congr_fun left z
    right_inv := fun z => DFunLike.congr_fun right z
    contMDiff_toFun := (open_range_analytic_iff (X:=↥V) V (F:V→V)).mp (hf.comp iv)
    contMDiff_invFun := (open_range_analytic_iff (X:=↥V) V (Gv:V→V)).mp gr }
  exact ⟨B,F,Gv,fun _ => rfl,fun _ => rfl,fun _ => rfl,recurs,v,hv,lim⟩

#print axioms open_range_analytic_iff
#print axioms actual_component_biholomorphism
end
end KiwiLean.R405.DynamicsCertificate
