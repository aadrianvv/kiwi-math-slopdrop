import KiwiLean.R403FinitePlanes

/-! # The crossing words are polynomials in the open half-space cuts

This argument applies to any subring of operators containing the
open half-spaces. In particular it applies to the ring of finite-cost
row propagators; no norm-closure claim for this ring is used.
-/

set_option autoImplicit false

open Set Filter MeasureTheory TopologicalSpace
open scoped Classical
noncomputable section
namespace KiwiLean.R403

open Trace

variable {E T L H ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {P : Set E → H →L[ℂ] H} {t : L →L[ℝ] E} {I : TracedIdeal (EndSec L H)}
    (Q : LiftedCuts P t I) (D : Subring (EndSec L H))

namespace Trace.LiftedCuts

def Test (A : Set E) : Prop := MeasurableSet A ∧ Q.cut A ∈ D

variable {Q D} {A B : Set E}

theorem Test.inter (ha : Q.Test D A) (hb : Q.Test D B) (hP : Spectral P) :
    Q.Test D (A ∩ B) := by
  refine ⟨ha.1.inter hb.1,?_⟩
  rw [← Q.inter hP ha.1 hb.1]
  exact D.mul_mem ha.2 hb.2

theorem Test.diff (ha : Q.Test D A) (hb : Q.Test D B) (hP : Spectral P) :
    Q.Test D (A \ B) := by
  refine ⟨ha.1.diff hb.1,?_⟩
  rw [Q.diff_eq hP ha.1 hb.1]
  exact D.sub_mem ha.2 (D.mul_mem hb.2 ha.2)

theorem Test.all [Finite ι] (ha : Q.Test D A) {b : ι → Set E}
    (hb : ∀ i, Q.Test D (b i)) (hP : Spectral P) :
    Q.Test D {z | z ∈ A ∧ ∀ i, z ∈ b i} := by
  let _ := Fintype.ofFinite ι
  suffices ∀ u : Finset ι, Q.Test D {z | z ∈ A ∧ ∀ i ∈ u, z ∈ b i} by
    simpa using this Finset.univ
  intro u
  induction u using Finset.induction_on with
  | empty => simpa using ha
  | @insert i u _ ih =>
    have he : {z | z ∈ A ∧ ∀ j ∈ insert i u, z ∈ b j} =
        {z | z ∈ A ∧ ∀ j ∈ u, z ∈ b j} ∩ b i := by
      ext z
      simp only [mem_ofPred_eq,mem_inter_iff,Finset.forall_mem_insert]
      tauto
    rw [he]
    exact ih.inter (hb i) hP

end Trace.LiftedCuts

variable [NormedAddCommGroup T] [NormedSpace ℝ T] [Finite ι] (S : Slab E T ι)

theorem Slab.symbols_in (hP : Spectral P)
    (hh : ∀ (h : E →L[ℝ] ℝ) (b : ℝ), Q.cut {z | h z < b} ∈ D)
    (m : E) (a : ℝ) :
    Q.cut (S.middle m) ∈ D ∧ Q.cut (S.border m a) ∈ D := by
  have lt (h : E →L[ℝ] ℝ) (b : ℝ) : Q.Test D {z | h z < b} :=
    ⟨measurableSet_lt h.continuous.measurable measurable_const, hh h b⟩
  have gt (h : E →L[ℝ] ℝ) (b : ℝ) : Q.Test D {z | b < h z} := by
    simpa only [neg_apply,neg_lt_neg_iff] using lt (-h) (-b)
  have hu : Q.Test D univ := by simpa using lt 0 1
  have le (h : E →L[ℝ] ℝ) (b : ℝ) : Q.Test D {z | h z ≤ b} := by
    have he : {z | h z ≤ b} = univ \ {z | b < h z} := by ext; simp
    rw [he]
    exact hu.diff (gt h b) hP
  have eq (h : E →L[ℝ] ℝ) (b : ℝ) : Q.Test D {z | h z = b} := by
    have he : {z | h z = b} = {z | h z ≤ b} \ {z | h z < b} := by
      ext z
      simp only [mem_ofPred_eq,Set.mem_sdiff,not_lt]
      exact le_antisymm_iff
    rw [he]
    exact (le h b).diff (lt h b) hP
  let b := fun i => {z | S.wall i z < S.cap i ∨ (S.wall i z = S.cap i ∧ S.wall i m < 0)}
  have hb (i : ι) : Q.Test D (b i) := by
    by_cases h : S.wall i m < 0
    · simpa only [b,h,and_true,← le_iff_lt_or_eq] using le (S.wall i) (S.cap i)
    · simpa only [b,h,and_false,or_false] using lt (S.wall i) (S.cap i)
  have hc := (gt S.height 0).inter (lt S.height S.width) hP
  have hm := hc.all hb hP
  have he : S.middle m = {z | z ∈ {z | 0 < S.height z} ∩ {z | S.height z < S.width} ∧
      ∀ i, z ∈ b i} := by ext z; simp [middle,directed,b,and_assoc]
  rw [he]
  exact ⟨hm.2,((eq S.height a).all hb hP).2⟩

theorem Slab.word_in (hP : Spectral P)
    (hh : ∀ (h : E →L[ℝ] ℝ) (b : ℝ), Q.cut {z | h z < b} ∈ D)
    {R : EndSec L H} (hr : R ∈ D) (m : E) (n : ℕ) :
    (R - (Q.cut (S.middle m) + Q.cut (S.border m S.width))) ^ n ∈ D := by
  have h := S.symbols_in Q D hP hh m S.width
  exact D.pow_mem (D.sub_mem hr (D.add_mem h.1 h.2)) n

end KiwiLean.R403
