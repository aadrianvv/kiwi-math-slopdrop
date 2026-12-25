import KiwiLean.R404.RingPositivePrices
import KiwiLean.R404.RingAdaptiveCollars

/-! # Uncertainty of arbitrary nested paint boundaries in the original sample

A single collar works simultaneously for the entire fixed finite panel
of quads, under an arbitrary conditioning event. Conditional on missing
the exceptional set, *any* choices of actual inner patches between the
two collar boundaries give the same switches, even irregular patches
chosen after inspecting the configuration. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RimRead
open Set MeasureTheory KiwiLean.R398.Arm.Transform.Stop.Cardy RingTransfer
open scoped Classical

def switchEvent (Q : Quad) (C : Set Site) : Set Config :=
  {w | paint C true w ∈ Q.event ∧ paint C false w ∉ Q.event}

theorem switch_measurable (Q : Quad) (C : Set Site) : MeasurableSet (switchEvent Q C) := by
  apply ReadsColors.measurableSet (S:=Q.sites) _ Q.domain.1
  intro u v eq
  have cmp (b : Bool) : paint C b u ∈ Q.event ↔ paint C b v ∈ Q.event := by
    apply Q.local_event
    intro x hx
    by_cases h : x ∈ C
    · simp [paint,h]
    simp only [paint,ite_eq_right h,eq hx]
  exact and_congr (cmp true) (not_congr (cmp false))

private theorem paint_event_mono (Q : Quad) {u v : Config} (sub : openSites u ⊆ openSites v) :
    u ∈ Q.event → v ∈ Q.event := by
  rintro ⟨x,hx,y,hy,path⟩
  exact ⟨x,hx,y,hy,path.mono (inter_subset_inter sub Subset.rfl)⟩

theorem switch_mono (Q : Quad) : Monotone (switchEvent Q) := by
  intro C D sub w h
  constructor
  · apply paint_event_mono Q _ h.1
    intro z hz
    change paint D true w z = true
    by_cases hd : z ∈ D
    · simp [paint,hd]
    have hc : z ∉ C := fun a => hd (sub a)
    simpa [openSites,paint,hc,hd] using hz
  intro wrong
  apply h.2 (paint_event_mono Q _ wrong)
  intro z hz
  change paint C false w z = true
  by_cases hd : z ∈ D
  · simp [openSites,paint,hd] at hz
  have hc : z ∉ C := fun a => hd (sub a)
  simpa [openSites,paint,hc,hd] using hz

theorem all_patch_collar {ι : Type*} [Fintype ι] (μ : Measure Config) [IsFiniteMeasure μ]
    (G : Set Config) (Q : ι → Quad) (C : ι → ℕ → Set Site) (nested : ∀ j, Monotone (C j))
    (k : ℕ) (kp : 0 < k) :
    ∃ i < k, ∀ D D' : ι → Config → Set Site,
      (∀ j w, C j i ⊆ D j w ∧ D j w ⊆ C j (i+1)) →
      (∀ j w, C j i ⊆ D' j w ∧ D' j w ⊆ C j (i+1)) →
      μ.real (G ∩ ⋃ j, {w | ¬ (w ∈ switchEvent (Q j) (D j w) ↔
        w ∈ switchEvent (Q j) (D' j w))}) ≤ (Fintype.card ι : ℝ) * μ.real G / k := by
  let E (j : ι) (i : ℕ) := switchEvent (Q j) (C j i)
  obtain ⟨i,ik,small⟩ := simultaneous_collar μ G E (fun j i => switch_measurable ..)
    (fun j => Or.inl ((switch_mono (Q j)).comp (nested j))) k kp
  refine ⟨i,ik,fun D D' d d' => (measureReal_mono (inter_subset_inter Subset.rfl ?_)).trans small⟩
  apply iUnion_mono
  intro j w changes
  change ¬ (w ∈ E j i ↔ w ∈ E j (i+1))
  intro endpoints
  obtain ⟨a,b⟩ := d j w
  obtain ⟨x,y⟩ := d' j w
  apply changes
  exact ⟨fun h => switch_mono (Q j) x (endpoints.mpr (switch_mono (Q j) b h)),
    fun h => switch_mono (Q j) a (endpoints.mpr (switch_mono (Q j) y h))⟩

#print axioms switch_mono
#print axioms all_patch_collar
end KiwiLean.R404.Triangular.RimRead
