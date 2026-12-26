import KiwiLean.R405.AnalyticSurfaceAtlas
import KiwiLean.R405.CommonSheetManifold

/-! # The holomorphic atlas on the actual pointed-image quotient
A single source chart may ramify and an ambient coordinate on the sphere may
be inverse rather than finite. Neither introduces an analytic transition
assumption: the same analytic test descends on every original sheet carrying
the same pointed image, after genuinely undoing the target chart as a germ.
-/
namespace KiwiLean.R405
open Set Filter Function Topology Complex AtlasCertificate
open scoped Manifold ContDiff
noncomputable section

/-- Two arbitrary spherical pair sheets may be examined in the same centered
ambient coordinates. A test on their *original* image filters can be pulled
back through the true local inverse on both parameter neighborhoods. -/
theorem ambient_same_analytic_test {Y:Type*} (P Q:ℂ→Y) (T:Y→ℂ × ℂ) (S:ℂ × ℂ→Y)
    (hiP:S ∘ T ∘ P =ᶠ[𝓝 0] P) (hiQ:S ∘ T ∘ Q =ᶠ[𝓝 0] Q)
    (haP:AnalyticAt ℂ (Prod.fst ∘ T ∘ P) 0) (haQ:AnalyticAt ℂ (Prod.fst ∘ T ∘ Q) 0)
    (hbP:AnalyticAt ℂ (Prod.snd ∘ T ∘ P) 0) (hbQ:AnalyticAt ℂ (Prod.snd ∘ T ∘ Q) 0)
    (h0P:(T (P 0)).1=0) (h0Q:(T (Q 0)).1=0)
    (nzP:¬∀ᶠ t in 𝓝 (0:ℂ),(T (P t)).1=0) (nzQ:¬∀ᶠ t in 𝓝 (0:ℂ),(T (Q t)).1=0)
    (h:imageRead P 0=imageRead Q 0) (W:Filter Y→ℂ) :
    AnalyticAt ℂ (W ∘ imageRead P) 0 ↔ AnalyticAt ℂ (W ∘ imageRead Q) 0 := by
  let V := W ∘ Filter.map S
  have eq : imageRead (T ∘ P) 0=imageRead (T ∘ Q) 0 := by rw [imageRead_postcomp,imageRead_postcomp,h]
  have E := same_trace_same_analytic_test haP h0P nzP hbP haQ h0Q nzQ hbQ eq V
  have ep : V ∘ imageRead (T ∘ P) =ᶠ[𝓝 0] W ∘ imageRead P :=
    hiP.eventuallyEq_nhds.mono fun _ eq' => congrArg W (local_chart_read_back T S P eq')
  have eq' : V ∘ imageRead (T ∘ Q) =ᶠ[𝓝 0] W ∘ imageRead Q :=
    hiQ.eventuallyEq_nhds.mono fun _ eq' => congrArg W (local_chart_read_back T S Q eq')
  exact ⟨fun a => (E.mp (a.congr ep.symm)).congr eq',
    fun a => (E.mpr (a.congr eq'.symm)).congr ep⟩

/-- The actual observation into image filters is injective by construction,
without choosing an inverse normalization of a singular curve. -/
def surfaceFilter {D Y:Type*} [TopologicalSpace D] (P:ℕ→D→Y) : StageSurface P→Filter Y :=
  Quotient.lift (fun w:Σ _:ℕ,D => Filter.map (stageTrace P) (𝓝 w)) (fun _ _ h => h)

theorem surfaceFilter_injective {D Y:Type*} [TopologicalSpace D] (P:ℕ→D→Y) :
    Injective (surfaceFilter P) := by
  intro x y
  induction x using Quotient.inductionOn' with | _ a =>
    induction y using Quotient.inductionOn' with | _ b =>
      intro e
      exact Quotient.sound e

theorem surfaceFilter_stage {D Y:Type*} [TopologicalSpace D] (P:ℕ→D→Y) (j:ℕ) (u:D) :
    surfaceFilter P (stagePoint P j u)=Filter.map (P j) (𝓝 u) := by
  change Filter.map (stageTrace P) (𝓝 (Sigma.mk (β:=fun _:ℕ => D) j u))=_
  rw [←(Topology.IsOpenEmbedding.sigmaMk (σ:=fun _:ℕ => D) (i:=j)).map_nhds_eq u,Filter.map_map]
  rfl

/-- Full chart-read transport on that quotient, not just equality of coarser
ambient image neighborhoods. The local parameter s may be branched; only its
images of neighborhoods nearby must be full neighborhoods. -/
theorem stage_coordinate_transfer {D Y:Type*} [TopologicalSpace D] (P:ℕ→D→Y)
    (j k:ℕ) (s t:ℂ→D) (hnS:∀ᶠ z in 𝓝 (0:ℂ),Filter.map s (𝓝 z)=𝓝 (s z))
    (hnT:∀ᶠ z in 𝓝 (0:ℂ),Filter.map t (𝓝 z)=𝓝 (t z))
    (same:stagePoint P j (s 0)=stagePoint P k (t 0))
    (T:Y→ℂ × ℂ) (S:ℂ × ℂ→Y)
    (hiP:S ∘ T ∘ P j ∘ s =ᶠ[𝓝 0] P j ∘ s) (hiQ:S ∘ T ∘ P k ∘ t =ᶠ[𝓝 0] P k ∘ t)
    (haP:AnalyticAt ℂ (Prod.fst ∘ T ∘ P j ∘ s) 0) (haQ:AnalyticAt ℂ (Prod.fst ∘ T ∘ P k ∘ t) 0)
    (hbP:AnalyticAt ℂ (Prod.snd ∘ T ∘ P j ∘ s) 0) (hbQ:AnalyticAt ℂ (Prod.snd ∘ T ∘ P k ∘ t) 0)
    (h0P:(T (P j (s 0))).1=0) (h0Q:(T (P k (t 0))).1=0)
    (nzP:¬∀ᶠ z in 𝓝 (0:ℂ),(T (P j (s z))).1=0)
    (nzQ:¬∀ᶠ z in 𝓝 (0:ℂ),(T (P k (t z))).1=0) (e:StageSurface P→ℂ) :
    AnalyticAt ℂ (e ∘ stagePoint P j ∘ s) 0 ↔ AnalyticAt ℂ (e ∘ stagePoint P k ∘ t) 0 := by
  let W := Function.extend (surfaceFilter P) e (fun _=>0)
  have read (l:ℕ) (v:ℂ→D) {z:ℂ} (hz:Filter.map v (𝓝 z)=𝓝 (v z)) :
      W (imageRead (P l ∘ v) z)=e (stagePoint P l (v z)) := by
    change W (Filter.map (P l ∘ v) (𝓝 z))=_
    rw [←Filter.map_map,hz,←surfaceFilter_stage]
    exact (surfaceFilter_injective P).extend_apply e (fun _=>0) _
  have eh : imageRead (P j ∘ s) 0=imageRead (P k ∘ t) 0 := by
    change Filter.map (P j ∘ s) (𝓝 0)=Filter.map (P k ∘ t) (𝓝 0)
    rw [←Filter.map_map,←Filter.map_map,hnS.self_of_nhds,hnT.self_of_nhds]
    exact (stagePoint_eq_iff P _ _ _ _).mp same
  have H := ambient_same_analytic_test (P j ∘ s) (P k ∘ t) T S hiP hiQ haP haQ hbP hbQ h0P h0Q nzP nzQ eh W
  have a : W ∘ imageRead (P j ∘ s) =ᶠ[𝓝 0] e ∘ stagePoint P j ∘ s := hnS.mono fun _ => read j s
  have b : W ∘ imageRead (P k ∘ t) =ᶠ[𝓝 0] e ∘ stagePoint P k ∘ t := hnT.mono fun _ => read k t
  exact ⟨fun h => (H.mp (h.congr a.symm)).congr b,fun h => (H.mpr (h.congr b.symm)).congr a⟩

/-- Openness of a genuine sheet rules out a locally constant chart germ, even
at a critical point of the original parametrization. -/
theorem open_chart_nonconstant {X:Type*} [TopologicalSpace X] (e:OpenPartialHomeomorph X ℂ)
    {x:X} (hx:x∈e.source) (p:ℂ→X) (hp:Filter.map p (𝓝 0)=𝓝 x) :
    ¬∀ᶠ z in 𝓝 (0:ℂ),e (p z)=e x := by
  intro h
  have H : {e x}∈Filter.map (e ∘ p) (𝓝 (0:ℂ)) := h
  rw [←Filter.map_map,hp,e.map_nhds_eq hx] at H
  have H' : ∀ᶠ z in 𝓝 (e x),z=e x := H
  have Hn : ∀ᶠ z in 𝓝[≠] (e x),z≠e x := self_mem_nhdsWithin
  obtain ⟨z,hne,he⟩ := (Hn.and (H'.filter_mono nhdsWithin_le_nhds)).exists
  exact hne he

#print axioms ambient_same_analytic_test
#print axioms stage_coordinate_transfer
#print axioms open_chart_nonconstant
end
end KiwiLean.R405
