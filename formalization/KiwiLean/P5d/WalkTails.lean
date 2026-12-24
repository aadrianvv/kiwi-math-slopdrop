import KiwiLean.P5d.MarkedScore
import KiwiLean.P5d.TailMoment
import KiwiLean.P5d.ResidualTail

/-! The two walk statistics satisfy the same deterministic cutting
hypotheses and the same geometric upper tail. -/
namespace KiwiLean.P5d
open Finset MeasureTheory ProbabilityTheory
noncomputable section

variable {d n : ℕ}

private def letter : Alphabet (VectorD d) Unit d := ⟨id,fun _ _ ↦ 0⟩

private theorem letter_accepts (R : VectorD d → VectorD d → Prop)
    (x : ℕ → VectorD d) (s : Finset ℕ) :
    letter.accepts R x s ↔ Chain R (walk x) s := by
  have he (t : ℕ → Unit) : letter.point x t = walk x := by
    funext i
    simp [Alphabet.point,letter]
  constructor
  · rintro ⟨t,ht⟩
    rwa [he] at ht
  · intro hx
    refine ⟨fun _ ↦ (),?_⟩
    rwa [he]

theorem walk_score (R : VectorD d → VectorD d → Prop)
    (hR : ∀ z x y, R (z+x) (z+y) → R x y)
    (hm : ∀ i j, MeasurableSet {x : ℕ → VectorD d | R (walk x i) (walk x j)}) :
    WordScore (fun n x ↦ chainLength R n (walk x)) := by
  have he : (fun n x ↦ chainLength R n (walk x)) = letter.score R := by
    funext n x
    unfold chainLength Alphabet.score
    exact congrArg (optimum (range n))
      (funext (fun s ↦ propext (letter_accepts R x s).symm))
  rw [he]
  apply letter.wordScore R hR
  intro s
  simp only [letter_accepts,Chain,Set.ofPred_forall]
  iterate 5 (apply MeasurableSet.iInter; intro)
  exact hm _ _

theorem vector_walk_measurable (i : ℕ) :
    Measurable (fun x : ℕ → VectorD d ↦ walk x i) :=
  Finset.measurable_fun_sum _ (fun j _ ↦ measurable_pi_apply j)

theorem weak_wordScore (d : ℕ) : WordScore (weakLis (d := d)) := by
  apply walk_score (· ≤ ·)
  · exact fun _ _ _ h ↦ le_of_add_le_add_left h
  · exact fun i j ↦ measurableSet_le (vector_walk_measurable i) (vector_walk_measurable j)

theorem strict_wordScore (d : ℕ) : WordScore (strictLis (d := d)) := by
  apply walk_score StrictStep
  · intro z x y h r
    exact lt_of_add_lt_add_left (show z r+x r < z r+y r from h r)
  · intro i j
    simp only [StrictStep,Set.ofPred_forall]
    exact MeasurableSet.iInter (fun r ↦ measurableSet_lt
      ((measurable_pi_apply r).comp (vector_walk_measurable i))
      ((measurable_pi_apply r).comp (vector_walk_measurable j)))

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℕ → VectorD d}

theorem WalkIID.word (h : WalkIID X μ) (n : ℕ) : WordIID X μ n where
  measurable := h.measurable
  independent := h.independent.precomp (g := fun i : Fin n ↦ i.val) Fin.val_injective
  identical i j := (h.identical i.val).symm.trans (h.identical j.val)

variable [IsProbabilityMeasure μ]

theorem WalkIID.weak_geometric (h : WalkIID X μ) (n : ℕ) :
    Geometric μ (fun ω ↦ weakLis n (X ω))
      (tailWidth (countMean μ (fun ω ↦ weakLis n (X ω)))) :=
  ((weak_wordScore d).restart (h.word n)).geometric

theorem WalkIID.strict_geometric (h : WalkIID X μ) (n : ℕ) :
    Geometric μ (fun ω ↦ strictLis n (X ω))
      (tailWidth (countMean μ (fun ω ↦ strictLis n (X ω)))) :=
  ((strict_wordScore d).restart (h.word n)).geometric

#print axioms WalkIID.weak_geometric
#print axioms WalkIID.strict_geometric
end
end KiwiLean.P5d
