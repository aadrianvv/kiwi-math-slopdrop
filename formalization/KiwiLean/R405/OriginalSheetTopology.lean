import KiwiLean.R405.ActualStageManifold

/-! # The real open collar and the spherical-target topology on its pointed germs

Nothing here assumes that a forward sheet embeds or is unramified. The local
collar parameters are the actual translates of the original complex coordinate.
Every open set of every sheet has open image; the full genuine quotient is Hausdorff
and second countable. Different poles in separate coordinate charts cause no exception.
-/
namespace KiwiLean.R405
open Set Filter Function Topology Complex AtlasCertificate
open scoped Manifold ContDiff
noncomputable section

def collarParam {U:Set ℂ} (u:U) (t:ℂ) : U :=
  by classical exact if h:t+u.1∈U then ⟨t+u.1,h⟩ else u

@[simp] theorem collarParam_zero {U:Set ℂ} (u:U) : collarParam u 0=u := by
  apply Subtype.ext
  simp [collarParam]

theorem collar_coordinate {U:Set ℂ} (hU:IsOpen U) (u:U) {t:ℂ} (ht:t+u.1∈U) :
    (fun z => (collarParam u z).1) =ᶠ[𝓝 t] (·+u.1) :=
  by
    have hu:∀ᶠ z:ℂ in 𝓝 t,z+u.1∈U := (continuousAt_id.add_const u.1).tendsto (hU.mem_nhds ht)
    exact hu.mono fun _ e => by simp only [collarParam,dite_eq_left e]

def planarCenteredSheet {U:Set ℂ} (hU:IsOpen U) : CenteredSheet U where
  param := collarParam
  center := collarParam_zero
  full u := by
    have hu : ∀ᶠ t:ℂ in 𝓝 0,t+u.1∈U :=
      ((continuous_id.add continuous_const).continuousAt (x:=0)).tendsto
        (hU.mem_nhds (show (0:ℂ)+u.1∈U by simp))
    filter_upwards [hu] with t ht
    apply Filter.map_injective (m:=((↑):U→ℂ)) Subtype.val_injective
    rw [Filter.map_map,hU.isOpenEmbedding_subtypeVal.map_nhds_eq]
    change Filter.map (fun z=>(collarParam u z).1) (𝓝 t)=𝓝 (collarParam u t).1
    rw [Filter.map_congr (collar_coordinate hU u ht),map_add_right_nhds]
    simp [collarParam,ht]
  shift u := by
    have h := collar_coordinate hU u (show (0:ℂ)+u.1∈U by simp)
    filter_upwards [h] with z hz
    have hz' : z+u.1∈U := hz ▸ (collarParam u z).2
    have hc:=collar_coordinate hU (collarParam u z)
      (show (0:ℂ)+(collarParam u z).1∈U by simp)
    have ht : Tendsto (·+z) (𝓝 (0:ℂ)) (𝓝 z) := by
      simpa only [id_eq,zero_add] using (continuousAt_id (x:=(0:ℂ))).add_const z |>.tendsto
    have hv := (collar_coordinate hU u hz').comp_tendsto ht
    filter_upwards [hc,hv] with t ht' hu'
    apply Subtype.ext
    change (collarParam u (t+z)).1=t+z+u.1 at hu'
    rw [ht',hu',hz]
    exact (add_assoc _ _ _).symm

/-- Two local source charts can be merged across the disjoint-union presentation
without changing either the first or the second filter of genuine observations. -/
theorem stage_read_in_source {D Y:Type*} [TopologicalSpace D] (P:ℕ→D→Y) (s:CenteredSheet D)
    (n:ℕ) (u:D) :
    imageRead (P n ∘ s.param u) 0=imageRead (stageTrace P) ⟨n,u⟩ ∧
    germFamily (P n ∘ s.param u) 0=germFamily (stageTrace P) ⟨n,u⟩ := by
  let d:ℂ→(Σ _:ℕ,D):=Sigma.mk (β:=fun _:ℕ=>D) n ∘ s.param u
  have H : ∀ᶠ z in 𝓝 (0:ℂ),Filter.map d (𝓝 z)=𝓝 (d z) :=
    (s.full u).mono fun z hz => by
      change Filter.map ((Sigma.mk (β:=fun _:ℕ=>D) n) ∘ s.param u) (𝓝 z)=_
      rw [←Filter.map_map,hz,(Topology.IsOpenEmbedding.sigmaMk (σ:=fun _:ℕ=>D) (i:=n)).map_nhds_eq]
      rfl
  have base : d 0=⟨n,u⟩ := by simp [d,s.center]
  constructor
  · change Filter.map (stageTrace P ∘ d) (𝓝 0)=_
    rw [←Filter.map_map,H.self_of_nhds,base]
    rfl
  · exact (germFamily_factor (x:=(0:ℂ)) (R:=stageTrace P) (d:=d)
      (F:=P n ∘ s.param u) .rfl H).trans (congrArg (germFamily (stageTrace P)) base)

theorem original_stages_dichotomy {D Y:Type*} [TopologicalSpace D] [TopologicalSpace Y] [T2Space Y]
    (P:ℕ→D→Y) (hc:∀n,Continuous (P n)) (s:CenteredSheet D) (A:AmbientPairReads P s)
    (w v:Σ _:ℕ,D) :
    (imageRead (stageTrace P) w=imageRead (stageTrace P) v →
      germFamily (stageTrace P) w=germFamily (stageTrace P) v) ∧
    (imageRead (stageTrace P) w≠imageRead (stageTrace P) v →
      Disjoint (germFamily (stageTrace P) w) (germFamily (stageTrace P) v)) := by
  have C:Continuous (stageTrace P):=continuous_sigma hc
  by_cases e:stageTrace P w=stageTrace P v
  swap
  · exact ⟨fun h => False.elim (e (imageRead_eq_forces_value C.continuousAt C.continuousAt h)),
      fun _ => germFamily_disjoint_of_values (Eventually.of_forall fun _=>C.continuousAt)
        (Eventually.of_forall fun _=>C.continuousAt) e⟩
  rcases w with ⟨n,u⟩
  rcases v with ⟨m,v⟩
  change P n u=P m v at e
  have X:=stage_read_in_source P s n u
  have Y':=stage_read_in_source P s m v
  rw [←X.1,←Y'.1,←X.2,←Y'.2]
  let y:=P n u
  apply local_chart_branch_dichotomy (P n ∘ s.param u) (P m ∘ s.param v) (A.read y) (A.undo y)
    (A.back _ _) (by simpa only [y,e] using A.back m v) (A.fst _ _) ?_
    (A.snd _ _) (by simpa only [y,e] using A.fst m v) ?_ (by simpa only [y,e] using A.snd m v)
  · simpa only [Function.comp_apply,s.center,y,A.centered] using A.non n u
  · simpa only [Function.comp_apply,s.center,y,e,A.centered] using A.non m v

/-- From actual local spherical coordinate reads alone, construct the Hausdorff
second-countable intrinsic analytic surface and the open maps of all original sheets. -/
theorem original_stage_surface {D Y:Type*} [TopologicalSpace D] [SecondCountableTopology D]
    [TopologicalSpace Y] [T2Space Y] (P:ℕ→D→Y) (hc:∀n,Continuous (P n))
    (s:CenteredSheet D) (A:AmbientPairReads P s) :
    (∀n,IsOpenMap (stagePoint P n)) ∧ T2Space (StageSurface P) ∧ SecondCountableTopology (StageSurface P) ∧
      ∃ cs:ChartedSpace ℂ (StageSurface P),letI:=cs; IsManifold 𝓘(ℂ) ω (StageSurface P) ∧ OriginalStageAtlasReads P s := by
  let ρ := imageRead (stageTrace P)
  have op : IsOpenMap (Quotient.mk (Setoid.ker ρ)) :=
    observation_quotient_open ρ fun w v => (original_stages_dichotomy P hc s A w v).1
  have stages : ∀n,IsOpenMap (stagePoint P n) := fun n => op.comp (isOpenMap_sigmaMk (i:=n))
  exact ⟨stages,observation_quotient_hausdorff ρ op (fun w v => (original_stages_dichotomy P hc s A w v).2),
    TopologicalSpace.Quotient.secondCountableTopology op,actual_stage_analytic_manifold P hc s A stages⟩

#print axioms planarCenteredSheet
#print axioms original_stage_surface
end
end KiwiLean.R405