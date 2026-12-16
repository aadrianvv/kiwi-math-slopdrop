import KiwiLean.R412.ActualTemporary
import KiwiLean.R412.TripCompression
import KiwiLean.R412.ForcedCrossing
import KiwiLean.R412.ChoiceTours

/-!
# R412: actual simultaneous assignment, tours and bounded itineraries

On the measured grid a single choice of positions works for every
bin and every graph edge. The temporary table and junction incidences
are constructed, not supplied. Only the coarse tests, static input and
accepted LP trial are used; course ordering is a later step.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Scheme.Catalogue.Junctions
open Adaptive Bump Perturbation

variable {X J I : Type*} {B L E : Type} [Fintype L] {R : Scheme X J I B L E}
  {C : R.Catalogue} (N : C.Junctions)
  [Fintype X] [Fintype E] [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L]
  {T : R.Trial} {H : R.LocalTests} {W : Series T.D (levels (Fintype.card X)) R.M}
  {σ : Grid X E R.b} (D : C.Choice T H W σ)

structure Ready [Fintype B] : Prop where
  respects : N.Respects T H W σ D
  placed : D.Placed (N.table D)
  tours : R.Tours (N.table D) (Fintype.card C.Test)

variable [Fintype B] {D N}

theorem Ready.across (a : N.Ready D) {V : E → Course X}
    (hV : (N.table D).Copies V) {x y : X} (h : R.graph.Adj x y) :
    ∃ m ≤ R.b, Across V R.U x y m := by
  obtain ⟨_,hp,hc⟩ := a.placed.edge h
  obtain ⟨m,hm,hu⟩ := hV.across hp hc
  have hh := H.allowance
  unfold StarPlan.allowance at hh
  exact ⟨m,by omega,hu⟩

theorem ready (N : C.Junctions) (H : R.LocalTests)
    (ht : TreeList R.graph R.trees R.W) (U : R.Pins) (K : R.Collars)
    (ha : ∃ u, R.aux u) (h : ¬T.crowded W (C.jobs T H) C.radius σ) :
    ∃ D : C.Choice T H W σ, N.Ready D := by
  obtain ⟨D,hD⟩ := N.choose_all T H W σ ha
  have hh := (N.compatible D hD).placed U K
  exact ⟨D,hD,hh,hh.tours ht h⟩

theorem exists_ready [Nonempty E] (N : C.Junctions) (T : R.Trial) (H : R.LocalTests)
    (ht : TreeList R.graph R.trees R.W) (U : R.Pins) (K : R.Collars) (ha : ∃ u, R.aux u) :
    ∃ (W : Series T.D (levels (Fintype.card X)) R.M) (σ : Grid X E R.b)
      (D : C.Choice T H W σ), N.Ready D := by
  obtain ⟨W⟩ := T.partitions H
  obtain ⟨σ,hσ,_⟩ := T.grid_exists W (C.jobs T H) C.radius H U C.radius_one
  exact ⟨W,σ,N.ready H ht U K ha hσ⟩

end KiwiLean.R412.Routing.Scheme.Catalogue.Junctions
