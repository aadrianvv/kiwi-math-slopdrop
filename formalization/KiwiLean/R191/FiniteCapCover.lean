import KiwiLean.R191.WetPatch
import KiwiLean.R191.PolarSupport

/-! # A finite cover by caps of a prescribed larger volume

Parallel enlargement gives a strict inequality at each original wet point.
Compactness then extracts finitely many of the open half-spaces. No claim
of bounded overlap, or of disjointness of the caps, is required.
-/
set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace KiwiLean.R191

variable {d : ℕ} {K : Set (Ambient d)}

theorem exists_finite_cap_cover (hK : IsCompact K) (hvol : volume K = 1) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s < t) (ht : t < 1) :
    ∃ (m : ℕ) (C : Fin m → Set (Ambient d)),
      (∀ i, C i ∈ smallCaps volume K (ENNReal.ofReal t)) ∧
      (∀ i, volume.real (C i) = t) ∧ wetPart volume K s ⊆ ⋃ i, C i := by
  let W := wetPart volume K s
  have he : volume.real K = 1 := by simp [Measure.real,hvol]
  have hW : IsCompact W :=
    hK.of_isClosed_subset (isClosed_wetPart volume hK.isClosed s) (wetPart_subset volume K _)
  have hw (x : W) : ∃ (l : Ambient d →L[ℝ] ℝ) (b : ℝ),
      b < l x ∧ volume.real {z | z ∈ K ∧ b ≤ l z} = t := by
    obtain ⟨l,a,hl,hax,ha⟩ := exact_cut_of_wet volume hK
      (show s ∈ Ico 0 (volume.real K) from ⟨hs,by rw [he]; exact hst.trans ht⟩) x.2
    obtain ⟨b,hb⟩ := exists_cut_volume volume hl hK
      (show t ∈ Icc 0 (volume.real K) from ⟨hs.trans hst.le,by rw [he]; exact ht.le⟩)
    refine ⟨l,b,lt_of_lt_of_le ?_ hax,hb⟩
    by_contra! h
    apply hst.not_ge
    rw [← hb,← ha]
    exact measureReal_mono (fun _ hz => ⟨hz.1,h.trans hz.2⟩)
      (measure_ne_top_of_subset (fun _ hz => hz.1) hK.measure_ne_top)
  choose l b hb hmass using hw
  let U (x : W) := {z | b x < l x z}
  let C (x : W) := {z | z ∈ K ∧ b x ≤ l x z}
  have ho (x) : IsOpen (U x) := isOpen_lt continuous_const (l x).continuous
  have hcov : W ⊆ ⋃ x, U x := fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,hb _⟩
  obtain ⟨I,hI⟩ := hW.elim_finite_subcover U ho hcov
  let e := I.equivFin.symm
  refine ⟨I.card,fun i => C (e i).val,?_,fun i => hmass _,?_⟩
  · intro i
    refine ⟨?_,l _,b _,rfl⟩
    have hfin : volume (C (e i).val) ≠ ⊤ :=
      measure_ne_top_of_subset (fun _ hz => hz.1) hK.measure_ne_top
    rw [← hmass (e i).val]
    exact (ENNReal.ofReal_toReal hfin).symm.le
  · intro z hz
    obtain ⟨x,hx,hz'⟩ := mem_iUnion₂.mp (hI hz)
    obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
    refine mem_iUnion.mpr ⟨i,?_⟩
    rw [hi]
    exact ⟨wetPart_subset volume K _ hz, (show b x < l x z from hz').le⟩

end KiwiLean.R191
