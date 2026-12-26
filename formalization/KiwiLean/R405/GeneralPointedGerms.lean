import KiwiLean.R405.AnalyticGermFamily
import Mathlib.Topology.Algebra.Group.Neighborhood

/-! # R405: arbitrary source centers and target coordinates

The previous singular-chart calculation was at a zero of a centered first coordinate.
This file pins the actual image point in a Hausdorff bidisk and transports both the
ordinary and once-lifted pointed image filters by honest coordinate translations. -/

namespace KiwiLean.R405
open Set Filter Topology

theorem imageRead_postcomp {X Y Z : Type*} [TopologicalSpace X] (τ : Y → Z) (P : X → Y) (x : X) :
    imageRead (τ ∘ P) x = Filter.map τ (imageRead P x) := Filter.map_map.symm

theorem germFamily_postcomp {X Y Z : Type*} [TopologicalSpace X] (τ : Y → Z) (P : X → Y) (x : X) :
    germFamily (τ ∘ P) x = Filter.map (Filter.map τ) (germFamily P x) := by
  change Filter.map (imageRead (τ ∘ P)) (𝓝 x) = Filter.map (Filter.map τ) (Filter.map (imageRead P) (𝓝 x))
  rw [Filter.map_map]
  apply Filter.map_congr
  exact .of_forall fun z => imageRead_postcomp τ P z

theorem imageRead_translate {Y : Type*} (P : ℂ → Y) (x : ℂ) :
    imageRead (fun w : ℂ => P (w+x)) 0 = imageRead P x := by
  change Filter.map (P ∘ (·+x)) (𝓝 0) = Filter.map P (𝓝 x)
  rw [← Filter.map_map, map_add_right_nhds, zero_add]

theorem germFamily_translate {Y : Type*} (P : ℂ → Y) (x : ℂ) :
    germFamily (fun w : ℂ => P (w+x)) 0 = germFamily P x := by
  have H := germFamily_factor (x := (0:ℂ)) (R := P) (d := (·+x))
    (F := fun w => P (w+x)) (Filter.EventuallyEq.rfl)
    (Filter.Eventually.of_forall fun w : ℂ => map_add_right_nhds x w)
  simpa using H

/-- Two arbitrary pointed disks: the same ordinary trace germ forces the same
nearby germ families. Centers and image points may be arbitrary and the two
parametrizations need not be regular. No abstract atlas hypothesis is needed. -/
theorem equal_trace_equal_germFamily_at {f g F G : ℂ → ℂ} {x y : ℂ}
    (hf : AnalyticAt ℂ f x) (hfn : ¬(∀ᶠ z in 𝓝 x, f z=f x)) (hg : AnalyticAt ℂ g x)
    (hF : AnalyticAt ℂ F y) (hFn : ¬(∀ᶠ z in 𝓝 y, F z=F y)) (hG : AnalyticAt ℂ G y)
    (he : imageRead (fun z => (f z,g z)) x = imageRead (fun z => (F z,G z)) y) :
    germFamily (fun z => (f z,g z)) x = germFamily (fun z => (F z,G z)) y := by
  let P (z:ℂ) := (f z,g z)
  let Q (z:ℂ) := (F z,G z)
  change imageRead P x = imageRead Q y at he
  have hx : Tendsto P (𝓝 x) (𝓝 (P x)) := hf.continuousAt.prodMk hg.continuousAt
  have hy : Tendsto Q (𝓝 y) (𝓝 (Q y)) := hF.continuousAt.prodMk hG.continuousAt
  have hx' : Tendsto P (𝓝 x) (𝓝 (Q y)) := by
    change imageRead P x ≤ _
    rw [he]; exact hy
  have hpt : P x=Q y := tendsto_nhds_unique hx hx'
  have hval : f x=F y := congrArg Prod.fst hpt
  let T (v:ℂ × ℂ) := (v.1-f x,v.2)
  have hTi : Function.Injective T := by
    intro v w h
    have H : (v.1-f x,v.2)=(w.1-f x,w.2) := h
    have h1 := congrArg (fun t : ℂ × ℂ => t.1) H
    have h2 := congrArg (fun t : ℂ × ℂ => t.2) H
    exact Prod.ext (sub_left_inj.mp h1) h2
  let f1 (w:ℂ) := f (w+x)-f x
  let g1 (w:ℂ) := g (w+x)
  let f2 (w:ℂ) := F (w+y)-f x
  let g2 (w:ℂ) := G (w+y)
  have hzero1 : f1 0=0 := by simp [f1]
  have hzero2 : f2 0=0 := by simp [f2,hval]
  have A1 : AnalyticAt ℂ (fun w : ℂ => f (w+x)) 0 := by
    apply AnalyticAt.comp (f := fun w : ℂ => w+x) (by simpa using hf) (by fun_prop)
  have B1 : AnalyticAt ℂ g1 0 := by
    apply AnalyticAt.comp (f := fun w : ℂ => w+x) (by simpa using hg) (by fun_prop)
  have A2 : AnalyticAt ℂ (fun w : ℂ => F (w+y)) 0 := by
    apply AnalyticAt.comp (f := fun w : ℂ => w+y) (by simpa using hF) (by fun_prop)
  have B2 : AnalyticAt ℂ g2 0 := by
    apply AnalyticAt.comp (f := fun w : ℂ => w+y) (by simpa using hG) (by fun_prop)
  have hn1 : ¬(∀ᶠ z in 𝓝 0, f1 z=0) := by
    intro H
    apply hfn
    have H1 : ∀ᶠ z in Filter.map (·+x) (𝓝 (0:ℂ)), f z=f x := by
      change ∀ᶠ w in 𝓝 (0:ℂ), f (w+x)=f x
      exact H.mono fun _ hw => sub_eq_zero.mp hw
    simpa only [map_add_right_nhds,zero_add] using H1
  have hn2 : ¬(∀ᶠ z in 𝓝 0, f2 z=0) := by
    intro H
    apply hFn
    have H1 : ∀ᶠ z in Filter.map (·+y) (𝓝 (0:ℂ)), F z=F y := by
      change ∀ᶠ w in 𝓝 (0:ℂ), F (w+y)=F y
      exact H.mono fun _ hw => (sub_eq_zero.mp hw).trans hval
    simpa only [map_add_right_nhds,zero_add] using H1
  have hcen : imageRead (fun z => (f1 z,g1 z)) 0 = imageRead (fun z => (f2 z,g2 z)) 0 := by
    change imageRead (fun w => (T ∘ P) (w+x)) 0 = imageRead (fun w => (T ∘ Q) (w+y)) 0
    rw [imageRead_translate,imageRead_translate,imageRead_postcomp,imageRead_postcomp,he]
  have sec := equal_trace_equal_germFamily (A1.fun_sub analyticAt_const) hzero1 hn1 B1
    (A2.fun_sub analyticAt_const) hzero2 hn2 B2 hcen
  change germFamily (fun w => (T ∘ P) (w+x)) 0 = germFamily (fun w => (T ∘ Q) (w+y)) 0 at sec
  rw [germFamily_translate,germFamily_translate,germFamily_postcomp,germFamily_postcomp] at sec
  exact (Filter.map_injective (Filter.map_injective hTi)) sec

#print axioms equal_trace_equal_germFamily_at
end KiwiLean.R405
