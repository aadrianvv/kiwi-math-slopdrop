import KiwiLean.R412.RationalWinner
import KiwiLean.R412.CanonicalCarrier

/-!
# R412: the rational acceptance test and a padding index

The test checks the actual finite answer, not the auxiliary bad
events used in the probability proof. In particular its execution
does not enumerate all possible random words.
-/

set_option autoImplicit false
open Finset
namespace KiwiLean.R412.Shifts.Exact

variable {X : Type*} [Fintype X] [DecidableEq X] {M : ℕ}

def pads (d : X → X → ℚ) (p : ℚ) (c : X → X) (x : X) : Bool :=
  decide (∀ y, d x y ≤ p → c y = c x)

def test (d : X → X → ℚ) (U : ℚ) (q : Fin M → X → X) : Bool :=
  let p := U/(8*M)
  decide (∀ i x y, q i x = q i y → d x y < U) &&
    decide (∀ x, ∃ i, pads d p (q i) x) &&
    decide (∀ i x, ((univ.filter fun y => d x y ≤ p).image (q i)).card ≤ M)

def seek (hM : 0 < M) (f : Fin M → Bool) : List (Fin M) → Fin M
  | [] => ⟨0,hM⟩
  | i::l => if f i then i else seek hM f l

omit [Fintype X] [DecidableEq X] in
lemma seek_ok {f : Fin M → Bool} (hM : 0 < M) {l : List (Fin M)} {i : Fin M}
    (hi : i ∈ l) (hf : f i) : f (seek hM f l) := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    rw [seek]
    split
    · assumption
    · next hn =>
      apply ih
      exact (List.mem_cons.mp hi).resolve_left (fun e => hn (e ▸ hf))

def padIndex (d : X → X → ℚ) (p : ℚ) (q : Fin M → X → X) (hM : 0 < M) (x : X) :=
  seek hM (fun i => pads d p (q i) x) (List.finRange M)

variable {D : PseudoMetricSpace X} {d : X → X → ℚ} {p U : ℚ} {q : Fin M → X → X}

lemma pads_iff (H : Scores d D) (p : ℚ) (c : X → X) (x : X) :
    pads d p c x ↔ ∀ y, pdist D x y ≤ p → c y = c x := by
  simp only [pads,decide_eq_true_eq,← H x _,Rat.cast_le]

open scoped Classical in
lemma test_iff (H : Scores d D) (U : ℚ) (q : Fin M → X → X) :
    test d U q ↔ Partitions D U M q := by
  let p := U/(8*(M:ℚ))
  have he : (p:ℝ) = (U:ℝ)/(8*M) := by simp [p]
  have hc (i : Fin M) (x : X) :
      ((univ.filter fun y => d x y ≤ p).image (q i)).card =
        (letI : DecidableEq X := fun a b => Classical.propDecidable (a = b)
         (univ.filter fun y => pdist D x y ≤ (U:ℝ)/(8*M)).image (q i)).card := by
    classical
    congr 1
    ext z
    simp only [mem_image,mem_filter,← he,← H x _,Rat.cast_le]
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,pads_iff H,Partitions,← and_assoc]
  change ((∀ i x y, q i x = q i y → d x y < U) ∧
    (∀ x, ∃ i, ∀ y, pdist D x y ≤ (p:ℝ) → q i y = q i x)) ∧
    (∀ i x, ((univ.filter fun y => d x y ≤ p).image (q i)).card ≤ M) ↔ _
  have hd (x y : X) : d x y < U ↔ pdist D x y < U := by rw [← H x y,Rat.cast_lt]
  simp only [hc,he,hd]

lemma padIndex_ok (H : Scores d D) (hM : 0 < M) (ht : test d U q)
    (x y : X) (hy : pdist D x y ≤ (U:ℝ)/(8*M)) :
    q (padIndex d (U/(8*M)) q hM x) y = q (padIndex d (U/(8*M)) q hM x) x := by
  let p := U/(8*(M:ℚ))
  have he : (p:ℝ) = (U:ℝ)/(8*M) := by simp [p]
  obtain ⟨i,hi⟩ := ((test_iff H U q).mp ht).2.1 x
  have hh : pads d p (q i) x := (pads_iff H _ _ _).mpr (by rw [he]; exact hi)
  have hc := seek_ok (f := fun i => pads d p (q i) x) hM (List.mem_finRange i) hh
  exact (pads_iff H _ _ _).mp hc y (by rw [he]; exact hy)

#print axioms test_iff
#print axioms padIndex_ok
end KiwiLean.R412.Shifts.Exact
