import KiwiLean.R404.RingRoughSignalInterval

/-! All mesh experiments use the same uniform draw. The first n
choices use only the probabilities of words of length at most n. -/
noncomputable section
namespace KiwiLean.R404.GPSRoom.Signals
open Set MeasureTheory Filter
open scoped Classical Topology

variable (ν : Measure Tape)

def draw (x : ℝ) (n : ℕ) : Bool :=
  decide (splitAt ν n (fun i => if _h : i < n then draw x i else false) ≤ x)
termination_by n

theorem draw_eq (x : ℝ) (n : ℕ) (u : Tape) (h : draw ν x ∈ word n u) :
    draw ν x n = decide (splitAt ν n u ≤ x) := by
  let v : Tape := fun i => if i < n then draw ν x i else false
  have old : v ∈ word n u := by
    intro i hi
    simpa [v,hi] using h i hi
  rw [← splitAt_eq ν old]
  conv_lhs => rw [draw]
  simp only [v,dite_eq_ite]

variable [IsProbabilityMeasure ν]

theorem bucket_next (x : ℝ) (n : ℕ) (u : Tape) :
    x ∈ bucket ν (n+1) u ↔ x ∈ bucket ν n u ∧ decide (splitAt ν n u ≤ x) = u n := by
  have pos := measureReal_nonneg (μ:=ν) (s:=first n u)
  have room : ν.real (first n u) ≤ ν.real (word n u) := measureReal_mono inter_subset_left
  simp only [bucket,mem_Ico,lower,word_real,splitAt]
  cases h : u n <;> simp only [Bool.false_eq_true,ite_true,ite_false,add_zero] <;> constructor
  · rintro ⟨le,small⟩
    exact ⟨⟨by linarith,by linarith⟩,decide_eq_false (not_le.mpr small)⟩
  · rintro ⟨⟨le,_⟩,small⟩
    exact ⟨by linarith,lt_of_not_ge (of_decide_eq_false small)⟩
  · rintro ⟨le,small⟩
    exact ⟨⟨by linarith,by linarith⟩,decide_eq_true le⟩
  rintro ⟨⟨_,small⟩,le⟩
  exact ⟨of_decide_eq_true le,by linarith⟩

theorem draw_word (x : ℝ) (n : ℕ) (u : Tape) :
    x ∈ Ico (0:ℝ) 1 ∧ draw ν x ∈ word n u ↔ x ∈ bucket ν n u := by
  induction n with
  | zero =>
    have e : word 0 u = univ := by ext; simp [word]
    simp [bucket,lower,e]
  | succ n ih =>
    rw [word_next,← and_assoc,bucket_next,← ih]
    exact and_congr_right fun h => by rw [draw_eq ν x n u h.2]

#print axioms draw_word
end KiwiLean.R404.GPSRoom.Signals
