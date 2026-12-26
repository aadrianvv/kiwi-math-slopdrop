import KiwiLean.S0047.Middle27SlimPieces
namespace KiwiLean.S0047.FiniteCore.Slim27.SignedPacket
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 1000000
theorem explicit_signed_atom {n : ℕ} (s a v : List ℕ) (q : Bool)
    (sort : s.SortedGE) (pos : ∀ i ∈ s, 0 < i)
    (turn : ShortTurn a v) (size : s.sum = n) (size' : v.sum = n)
    (check : 0 < shortNumerator n s v q) :
    Occurs (rowsShape s) (columnShape a) q := by
  let A := ofRowLens s sort
  let B := ofRowLens v turn.1
  have E : A.rowLens = s := rowLens_ofRowLens_eq_self pos
  have F : B.rowLens = v := rowLens_ofRowLens_eq_self turn.2.1
  have S : rowsShape s = A := by rw [←E,rowsShape_rowLens]
  have V : columnShape a = B := by
    have H := source_turn (short_turn turn)
    rw [rowsShape,transpose_transpose,←F,rowsShape_rowLens] at H
    exact H
  have C : A.card = n := by rw [←sum_rowLens_eq_card,E,size]
  have D : B.card = n := by rw [←sum_rowLens_eq_card,F,size']
  let r := canonicalTableau A C
  let t := canonicalTableau B D
  rw [S,V]
  apply Occurs.from_one r t
  apply signedMultiplicity_pos_of_rowNumerator r t q shorterEndpoint (shorter_genuine r) (shorter_genuine t)
  rw [E,F,←short_numerator_eq]
  exact check

def Orient (u v : List ℕ) : Prop := u.Perm v ∨ ShortTurn u v

instance (u v : List ℕ) : Decidable (Orient u v) := by unfold Orient; infer_instance

theorem orient_occurs {u v c : List ℕ} {p : Bool} (fit : Orient u v)
    (H : Occurs (rowsShape u) (columnShape c) p) : Occurs (rowsShape v) (columnShape c) p := by
  rcases fit with h|h
  · rw [←rowsShape_perm h]
    exact H
  · rw [←source_turn (short_turn h)]
    exact H.source_transpose

/-- Each child can be put in either source orientation, and the joined source
can be conjugated again. The target columns concatenate without conjugating
either target. Matching signs give the symmetric sector. -/
theorem signed_join {u w u' v a v' r y : List ℕ} {p q : Bool}
    (H : Occurs (rowsShape u) (columnShape w) p)
    (A : Occurs (rowsShape v) (columnShape a) q)
    (hu : Orient u u') (hv : Orient v v') (hout : Orient (u'++v') r)
    (pack : (w++a).Perm y) : Occurs (rowsShape r) (columnShape y) (p==q) := by
  have E : hAdd (columnShape w) (columnShape a) = columnShape y := by
    apply eq_of_rows
    intro k
    rw [hAdd_row,columnShape_rowLen,columnShape_rowLen,columnShape_rowLen,←pack.countP_eq,
      List.countP_append]
  have T := (orient_occurs hu H).vertical (orient_occurs hv A)
  rw [←rowsShape_append,E] at T
  exact orient_occurs hout T

structure Row where
  source : List ℕ
  cols : List ℕ
  sym : Bool
  deriving Inhabited, DecidableEq

def Row.Real (r : Row) := Occurs (rowsShape r.source) (columnShape r.cols) r.sym

structure Step where
  left : ℕ
  right : ℕ
  leftRows : List ℕ
  rightRows : List ℕ
  deriving Inhabited,DecidableEq

def Fits (A B R : Row) (h : Step) : Prop :=
  Orient A.source h.leftRows ∧ Orient B.source h.rightRows ∧ Orient (h.leftRows++h.rightRows) R.source ∧
  (A.cols++B.cols).Perm R.cols ∧ R.sym = (A.sym==B.sym)

instance (A B R : Row) (h : Step) : Decidable (Fits A B R h) := by unfold Fits; infer_instance

theorem fits_sound {A B R : Row} {h : Step} (ok : Fits A B R h)
    (left : A.Real) (right : B.Real) : R.Real := by
  rcases ok with ⟨a,b,c,k,p⟩
  unfold Row.Real at *
  rw [p]
  exact signed_join left right a b c k

/-- Generic acyclic certificate theorem. The authentic positive leaves are inputs;
a Boolean/table calculation can only discharge the genuine elementary shape and sign
identities of an internal step, never a leaf's representation-theoretic obligation. -/
theorem signed_dag_sound {N : ℕ} (T : ℕ → Row) (next : ℕ → Option Step)
    (leaves : ∀ i < N, next i = none → (T i).Real)
    (steps : ∀ i < N, ∀ h, next i = some h →
      h.left < i ∧ h.right < i ∧ Fits (T h.left) (T h.right) (T i) h) :
    ∀ i < N, (T i).Real := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro bound
    cases t : next i with
    | none => exact leaves i bound t
    | some h =>
      obtain ⟨a,b,f⟩ := steps i bound h t
      exact fits_sound f (ih _ a (lt_trans a bound)) (ih _ b (lt_trans b bound))

#print axioms explicit_signed_atom
#print axioms signed_join
#print axioms signed_dag_sound
end
end KiwiLean.S0047.FiniteCore.Slim27.SignedPacket
