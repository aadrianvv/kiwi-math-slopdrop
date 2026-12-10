module

public import KiwiLean.AuditC3Statistic
public import Mathlib.Combinatorics.SimpleGraph.Maps

@[expose] public section
namespace KiwiLean.AuditC3
open MeasureTheory Set
open scoped unitInterval Classical
variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}

theorem chosenProbability_iso (e : G ≃g H) (v : V) :
    chosenProbability H (e v) = chosenProbability G v := by
  let m := MeasurableEquiv.piCongrLeft (fun _ : W => I) e.toEquiv
  have hm := volume_measurePreserving_piCongrLeft (fun _ : W => I) e.toEquiv
  have hval (y : V → I) (w : V) : m y (e w) = y w :=
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : W => I) e.toEquiv y w
  have hc (a b : V) : inClosed H (e a) (e b) ↔ inClosed G a b := by
    simp [inClosed,e.map_rel_iff]
  have hset : m ⁻¹' {y | chosen H y (e v)} = {y | chosen G y v} := by
    ext y
    change chosen H (m y) (e v) ↔ chosen G y v
    constructor
    · rintro ⟨c,hcv,h⟩
      obtain ⟨c,rfl⟩ := e.surjective c
      exact ⟨c, (hc _ _).mp hcv, fun w hw hn => by
        simpa only [hval] using h (e w) ((hc _ _).mpr hw) (e.injective.ne hn)⟩
    · rintro ⟨c,hcv,h⟩
      refine ⟨e c, (hc _ _).mpr hcv, ?_⟩
      intro w hw hn
      obtain ⟨w,rfl⟩ := e.surjective w
      simp only [hval]
      exact h w ((hc _ _).mp hw) (fun he => hn (congrArg e he))
  have hp := hm.measure_preimage (measurableSet_chosen H (e v)).nullMeasurableSet
  change volume (m ⁻¹' _) = _ at hp
  rw [hset] at hp
  exact congrArg ENNReal.toReal hp.symm

theorem expectedDistinct_iso (e : G ≃g H) : expectedDistinct G = expectedDistinct H := by
  rw [expectedDistinct_eq,expectedDistinct_eq, ← e.toEquiv.sum_comp (chosenProbability H)]
  exact Finset.sum_congr rfl fun v _ => (chosenProbability_iso e v).symm

#print axioms expectedDistinct_iso
end KiwiLean.AuditC3
