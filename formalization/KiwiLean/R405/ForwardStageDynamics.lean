import Mathlib.Topology.Constructions
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Dynamics.FixedPoints.Basic

/-! # R405: the actual stage advance and semiconjugacy on the quotient

This is a descent theorem on true images of neighborhood filters, not an
assumption that a map on the quotient has already been constructed. The two
meromorphic coordinates of the paper are the projections of this joint map. -/

namespace KiwiLean.R405
open Set Filter Topology Function

def stageTrace {X Y : Type*} (P : ℕ → X → Y) : (Σ _ : ℕ, X) → Y := fun w => P w.1 w.2

def stageAdvance {X : Type*} : (Σ _ : ℕ, X) → (Σ _ : ℕ, X) := fun w => ⟨w.1+1,w.2⟩

abbrev StageSurface {X Y : Type*} [TopologicalSpace X] (P : ℕ → X → Y) :=
  Quotient (Setoid.ker (fun w : Σ _ : ℕ, X => Filter.map (stageTrace P) (𝓝 w)))

theorem stageAdvance_continuous {X : Type*} [TopologicalSpace X] :
    Continuous (stageAdvance (X:=X)) := continuous_sigma fun n => continuous_sigmaMk (σ:=fun _ : ℕ => X) (i:=n+1)

theorem stageAdvance_open {X : Type*} [TopologicalSpace X] :
    IsOpenMap (stageAdvance (X:=X)) := isOpenMap_sigma.mpr fun n => isOpenMap_sigmaMk (σ:=fun _ : ℕ => X) (i:=n+1)

theorem stage_read_advance {X Y : Type*} [TopologicalSpace X]
    (P : ℕ → X → Y) (A : Y → Y) (h : ∀ n z, P (n+1) z = A (P n z)) (w : Σ _ : ℕ, X) :
    Filter.map (stageTrace P) (𝓝 (stageAdvance w)) =
      Filter.map A (Filter.map (stageTrace P) (𝓝 w)) := by
  rw [← stageAdvance_open.map_nhds_eq (stageAdvance_continuous.continuousAt (x:=w)),
    Filter.map_map, Filter.map_map]
  apply Filter.map_congr
  exact .of_forall fun v => h v.1 v.2

/-- The descended forward operation on *all* sheets. This does not require the
union of images to be closed or any global properness of the parameter maps. -/
def surfaceAdvance {X Y : Type*} [TopologicalSpace X]
    (P : ℕ → X → Y) (A : Y → Y) (h : ∀ n z, P (n+1) z = A (P n z)) :
    StageSurface P → StageSurface P := Quotient.map stageAdvance (by
  intro a b hab
  change Filter.map (stageTrace P) (𝓝 a) = Filter.map (stageTrace P) (𝓝 b) at hab
  change Filter.map (stageTrace P) (𝓝 (stageAdvance a)) = Filter.map (stageTrace P) (𝓝 (stageAdvance b))
  rw [stage_read_advance P A h, stage_read_advance P A h, hab])

theorem surfaceAdvance_continuous {X Y : Type*} [TopologicalSpace X]
    (P : ℕ → X → Y) (A : Y → Y) (h : ∀ n z, P (n+1) z = A (P n z)) :
    Continuous (surfaceAdvance P A h) :=
  isQuotientMap_quotient_mk'.continuous_iff.mpr (continuous_quotient_mk'.comp stageAdvance_continuous)

/-- The actual ambient coordinate pair descends, by uniqueness of a Hausdorff limit. -/
def surfaceValue {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (P : ℕ → X → Y) (hP : ∀ n, Continuous (P n)) : StageSurface P → Y :=
  Quotient.lift (stageTrace P) (by
    intro x y he
    have hc : Continuous (stageTrace P) := continuous_sigma hP
    apply tendsto_nhds_unique (hc.continuousAt (x:=x)).tendsto
    change Filter.map (stageTrace P) (𝓝 x) = Filter.map (stageTrace P) (𝓝 y) at he
    change Filter.map (stageTrace P) (𝓝 x) ≤ _
    rw [he]; exact hc.continuousAt (x:=y))

theorem surfaceValue_continuous {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (P : ℕ → X → Y) (hP : ∀ n, Continuous (P n)) : Continuous (surfaceValue P hP) :=
  isQuotientMap_quotient_mk'.continuous_iff.mpr (continuous_sigma hP)

theorem surface_semiconj {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (P : ℕ → X → Y) (hP : ∀ n, Continuous (P n)) (A : Y → Y)
    (h : ∀ n z, P (n+1) z = A (P n z)) :
    Semiconj (surfaceValue P hP) (surfaceAdvance P A h) A := by
  intro w
  induction w using Quotient.inductionOn' with
  | _ x => exact h x.1 x.2

def stagePoint {X Y : Type*} [TopologicalSpace X] (P : ℕ → X → Y) (j : ℕ) (z : X) :
    StageSurface P :=
  Quotient.mk (Setoid.ker (fun w : Σ _ : ℕ, X => Filter.map (stageTrace P) (𝓝 w))) ⟨j,z⟩

/-- For the actual forward sequence of a single map in the ambient space this gives
the entire diagram for every iterate and every original parameter, without an
assumption that a dynamical system has already been placed on the surface. -/
theorem whole_forward_dynamics {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (A : Y → Y) (s : X → Y) (hA : Continuous A) (hs : Continuous s) :
    ∃ (g : StageSurface (fun n => A^[n] ∘ s) → StageSurface (fun n => A^[n] ∘ s))
      (H : StageSurface (fun n => A^[n] ∘ s) → Y),
      Continuous g ∧ Continuous H ∧ Semiconj H g A ∧
      (∀ j z, H (stagePoint (fun k => A^[k] ∘ s) j z) = A^[j] (s z)) ∧
      (∀ n j z, g^[n] (stagePoint (fun k => A^[k] ∘ s) j z) = stagePoint (fun k => A^[k] ∘ s) (j+n) z) := by
  let P (n : ℕ) := A^[n] ∘ s
  have hp : ∀ n, Continuous (P n) := fun n => (hA.iterate n).comp hs
  have hw : ∀ n z, P (n+1) z = A (P n z) := fun n z => iterate_succ_apply' A n (s z)
  refine ⟨surfaceAdvance P A hw,surfaceValue P hp,surfaceAdvance_continuous P A hw,
    surfaceValue_continuous P hp,surface_semiconj P hp A hw,fun _ _ => rfl,?_⟩
  intro n j z
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply',ih]
    rfl

#print axioms whole_forward_dynamics
end KiwiLean.R405