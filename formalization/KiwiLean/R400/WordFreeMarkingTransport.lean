import KiwiLean.R400.WordTraceArithmetic
import KiwiLean.R400.LambdaWordMonodromy
import KiwiLean.R400.FreeLoopMarking

/-!
# R400 §1: transport the actual marking under rotation and value swap

The certificate's cyclic representative is a statement about a list;
the analytical lift needs a marking of the actual image loop. A closed
loop's starting point can be moved continuously. The modular target
reflection interchanges the two literal marked generators at the same
basepoint and sends the image loop of f to that of 1 − f.
-/

set_option autoImplicit false

namespace KiwiLean.R400

open unitInterval
open LambdaCompactReduction LambdaMarkedLoops LambdaWordMonodromy

noncomputable section

/-- A homotopy through genuine closed curves, with unrestricted moving
basepoint. The path endpoints of each intermediate curve agree. -/
abbrev ClosedLoopHomotopy {X : Type*} [TopologicalSpace X] {x y : X}
    (p : Path x x) (q : Path y y) :=
  ContinuousMap.HomotopyWith p.toContinuousMap q.toContinuousMap (fun curve => curve 0 = curve 1)

def closedLoopHomotopyFromSquare {X : Type*} [TopologicalSpace X] {x y : X}
    {p : Path x x} {q : Path y y} (H : C(I × I, X))
    (start : ∀ u, H (0, u) = p u) (finish : ∀ u, H (1, u) = q u)
    (closed : ∀ s, H (s, 0) = H (s, 1)) : ClosedLoopHomotopy p q where
  toContinuousMap := H
  map_zero_left := start
  map_one_left := finish
  prop' := closed

def Path.Homotopy.toClosedLoopHomotopy {X : Type*} [TopologicalSpace X] {x : X}
    {p q : Path x x} (H : p.Homotopy q) : ClosedLoopHomotopy p q where
  toHomotopy := H.toHomotopy
  prop' := fun s => (H.source s).trans (H.target s).symm

private def wrapOnce {X : Type*} [TopologicalSpace X] {x : X} (loop : Path x x)
    (u : ℝ) : X := if u ≤ 1 then loop.extend u else loop.extend (u - 1)

private theorem continuous_wrapOnce {X : Type*} [TopologicalSpace X] {x : X}
    (loop : Path x x) : Continuous (wrapOnce loop) := by
  apply Continuous.if_le loop.extend.continuous
    (loop.extend.continuous.comp (continuous_id.sub continuous_const))
    continuous_id continuous_const
  intro u hu
  change u = 1 at hu
  subst u
  change loop.extend 1 = loop.extend ((1 : ℝ) - 1)
  rw [sub_self, Path.extend_one, Path.extend_zero]

/-- Move the basepoint of a concatenation through its first half-turn.
At the end the identical oriented curve traverses the two paths in
the opposite order, with no reversal of either path. -/
def closedLoopTransSwap {X : Type*} [TopologicalSpace X] {x y : X}
    (p : Path x y) (q : Path y x) :
    ClosedLoopHomotopy (p.trans q) (q.trans p) where
  toFun st := wrapOnce (p.trans q) ((st.2 : ℝ) + (st.1 : ℝ) / 2)
  continuous_toFun := (continuous_wrapOnce _).comp (by fun_prop)
  map_zero_left := by
    intro u
    change wrapOnce (p.trans q) ((u : ℝ) + 0 / 2) = (p.trans q) u
    simpa only [zero_div, add_zero, wrapOnce, ite_eq_left u.2.2] using (p.trans q).extend_extends' u
  map_one_left := by
    intro u
    change wrapOnce (p.trans q) ((u : ℝ) + 1 / 2) = (q.trans p) u
    rw [← Path.extend_extends' (q.trans p) u]
    by_cases h : (u : ℝ) ≤ 1 / 2
    · rw [wrapOnce, ite_eq_left (by linarith), Path.extend_trans_of_half_le _ _ (by linarith [u.2.1]),
        Path.extend_trans_of_le_half _ _ h]
      congr 1
      ring
    · rw [wrapOnce, ite_eq_right (by linarith), Path.extend_trans_of_le_half _ _ (by linarith [u.2.2]),
        Path.extend_trans_of_half_le _ _ (lt_of_not_ge h).le]
      congr 1
      ring
  prop' := by
    intro s
    change wrapOnce (p.trans q) (0 + (s : ℝ) / 2) = wrapOnce (p.trans q) (1 + (s : ℝ) / 2)
    by_cases h : (s : ℝ) = 0
    · simp [h, wrapOnce]
    · have hs : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 (Ne.symm h)
      rw [zero_add, wrapOnce, ite_eq_left (by linarith [s.2.2]), wrapOnce, ite_eq_right (by linarith)]
      congr 1
      ring

/-- The right-associated marked word path, after splitting the word
into two chunks, has the same based homotopy class as the two chunks
concatenated in order. -/
theorem wordLoop_append_homotopic (y : ℝ) (hy : 1 ≤ y) (left right : Word) :
    (wordLoop y hy (left ++ right)).Homotopic ((wordLoop y hy left).trans (wordLoop y hy right)) := by
  induction left with
  | nil => exact (Path.Homotopic.refl_trans (wordLoop y hy right)).symm
  | cons l rest ih =>
    change ((letterLoop y hy l).trans (wordLoop y hy (rest ++ right))).Homotopic
      (((letterLoop y hy l).trans (wordLoop y hy rest)).trans (wordLoop y hy right))
    exact ((Path.Homotopic.refl _).hcomp ih).trans (Path.Homotopic.trans_assoc _ _ _).symm

/-- A certified list rotation really gives a free homotopy of the two
literal marked paths. Their chosen endpoint basing is the same; the
intermediate closed curves are allowed to move their basepoint. -/
def wordLoop_rotate_free (y : ℝ) (hy : 1 ≤ y) (word : Word) (i : ℕ) :
    ClosedLoopHomotopy (wordLoop y hy (rotate word i)) (wordLoop y hy word) := by
  let p := wordLoop y hy (word.take i)
  let q := wordLoop y hy (word.drop i)
  have splitOriginal : (wordLoop y hy word).Homotopic (p.trans q) := by
    simpa only [List.take_append_drop] using wordLoop_append_homotopic y hy (word.take i) (word.drop i)
  have splitRotated : (wordLoop y hy (rotate word i)).Homotopic (q.trans p) :=
    wordLoop_append_homotopic y hy (word.drop i) (word.take i)
  exact (Path.Homotopy.toClosedLoopHomotopy splitRotated.some).trans
    ((closedLoopTransSwap q p).trans (Path.Homotopy.toClosedLoopHomotopy splitOriginal.some).symm)

theorem reflectTarget_involutive : Function.Involutive reflectTarget := by
  intro z
  apply Subtype.ext
  change 1 - (1 - (z : ℂ)) = (z : ℂ)
  ring

private theorem loopB_reflect_apply (y : ℝ) (hy : 1 ≤ y) (u : I) :
    loopB y hy u = reflectTarget (loopA y hy u) :=
  congrArg (fun p : Path baseTarget baseTarget => p u) (loopB_reflect y hy)

private theorem loopA_reflect_apply (y : ℝ) (hy : 1 ≤ y) (u : I) :
    loopA y hy u = reflectTarget (loopB y hy u) := by
  rw [loopB_reflect_apply, reflectTarget_involutive]

private theorem letterLoop_switchValues_apply (y : ℝ) (hy : 1 ≤ y) (l : Letter) (u : I) :
    letterLoop y hy l.switchValues u = reflectTarget (letterLoop y hy l u) := by
  cases l
  · exact loopB_reflect_apply y hy u
  · exact loopA_reflect_apply y hy u
  · exact loopB_reflect_apply y hy (unitInterval.symm u)
  · exact loopA_reflect_apply y hy (unitInterval.symm u)

/-- Value interchange is literal: reflection of the marked path
at the fixed basepoint 1/2 is the path for the switched word,
including inverse letters, with the same time parameter. -/
theorem wordLoop_switchValues_apply (y : ℝ) (hy : 1 ≤ y) (word : Word) (u : I) :
    wordLoop y hy (switchWordValues word) u = reflectTarget (wordLoop y hy word u) := by
  induction word generalizing u with
  | nil => exact reflectTarget_base.symm
  | cons l w ih =>
    simp only [switchWordValues, List.map_cons, wordLoop, Path.trans_apply]
    split_ifs
    · exact letterLoop_switchValues_apply y hy l _
    · exact ih _

/-- Postcompose the entire free marking with value reflection. The
new endpoint can be specified by its exact pointwise reflected path,
so the same lemma applies to the original image loop of 1 − f. -/
def reflect_word_free_marking (y : ℝ) (hy : 1 ≤ y) (word : Word)
    {x x' : PuncturedPlane} {γ : Path x x} {γ' : Path x' x'}
    (marking : ClosedLoopHomotopy (wordLoop y hy word) γ)
    (reflected : ∀ u, γ' u = reflectTarget (γ u)) :
    ClosedLoopHomotopy (wordLoop y hy (switchWordValues word)) γ' where
  toFun su := reflectTarget (marking su)
  continuous_toFun := reflectTarget_continuous.comp marking.continuous
  map_zero_left := by
    intro u
    change reflectTarget (marking (0, u)) = wordLoop y hy (switchWordValues word) u
    rw [marking.apply_zero, wordLoop_switchValues_apply]
    rfl
  map_one_left := by
    intro u
    change reflectTarget (marking (1, u)) = γ' u
    rw [marking.apply_one, reflected]
    rfl
  prop' := fun s => congrArg reflectTarget (marking.prop s)

/-- Consume the actual rotation identity from the finite certificate
and prepare the free marking expected by the analytic lift. -/
def rotate_word_free_marking (y : ℝ) (hy : 1 ≤ y) (word representative : Word) (i : ℕ)
    (rotation : rotate word i = representative) {x : PuncturedPlane} {γ : Path x x}
    (marking : ClosedLoopHomotopy (wordLoop y hy word) γ) :
    ClosedLoopHomotopy (wordLoop y hy representative) γ := by
  subst representative
  exact (wordLoop_rotate_free y hy word i).trans marking

end

end KiwiLean.R400
