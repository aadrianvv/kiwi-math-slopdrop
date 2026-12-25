import Mathlib.MeasureTheory.Constructions.Cylinders
/-! An arbitrary Borel cap event can be evaluated by a *Borel* predicate
on countably many cap times. No path regularity, tightness, or continuity
of the event is required. This is the interface for the future Markov mark. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set MeasureTheory

theorem counted_cap_mark {ι X:Type*} [MeasurableSpace X] [Inhabited X] {A:Set (ι→X)}
    (ma:MeasurableSet A):∃ I:Set ι,∃ B:Set (I→X),I.Countable ∧ MeasurableSet B ∧ A=I.domRestrict ⁻¹' B := by
  classical
  obtain ⟨I,B,hI,E⟩:=ma.eq_preimage_restrict_countable
  let ext:(I→X)→(ι→X):=fun z i=>if h:i∈I then z ⟨i,h⟩ else default
  have mx:Measurable ext:=by
    apply Measurable.of_eval;intro i
    by_cases h:i∈I
    · simpa only [ext,dite_eq_left h] using (measurable_pi_apply (X:=fun _:I=>X) (⟨i,h⟩:I))
    · simpa only [ext,dite_eq_right h] using (measurable_const (a:=(default:X)) : Measurable (fun _:(I→X)=> default))
  have inv(z:I→X):I.domRestrict (ext z)=z:=by
    funext i;change (if h:i.val∈I then z ⟨i.val,h⟩ else default)=z i
    simp only [dite_eq_left i.property]
  have pre:ext ⁻¹' A=B:=by
    ext z;rw [E];change I.domRestrict (ext z)∈B ↔ z∈B
    rw [inv z]
  exact ⟨I,B,hI,pre ▸ mx ma,E⟩
#print axioms counted_cap_mark
end KiwiLean.R007.Gaussian
