import KiwiLean.R412.GuessSelect

/-!
# R412: the one-round executable update for a finite catalogue

Only pending guesses draw another tape. The retained layout and
measured objective for a completed guess are never recomputed or
replaced. The finite prefix calculation describes this successive
procedure; its length is not a timeout parameter of the algorithm.
-/

set_option autoImplicit false
namespace KiwiLean.R412.PrivateGrid.Arena

variable {I A Ω : Type*} {B : I → Type*}

def advance (f : Ω → Guarded A) (s : Guarded A) (u : Ω) : Guarded A :=
  match s with
  | none => f u
  | some a => some a

def first (f : Ω → Guarded A) : (n : ℕ) → (Fin n → Ω) → Guarded A
  | 0, _ => none
  | n+1, w => advance f (first f n (fun j => w j.castSucc)) (w (Fin.last n))

theorem first_none (f : Ω → Guarded A) (n : ℕ) (w : Fin n → Ω) :
    first f n w = none ↔ ∀ j, f (w j) = none := by
  induction n with
  | zero => simp [first]
  | succ n ih =>
    rw [first,Fin.forall_fin_succ']
    rw [← ih (fun j => w j.castSucc)]
    cases first f n (fun j => w j.castSucc) <;> simp [advance]

theorem first_at {f : Ω → Guarded A} {n : ℕ} {w : Fin n → Ω} {z : Option A}
    (h : first f n w = some z) : ∃ j, f (w j) = some z := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    rw [first] at h
    cases he : first f n (fun j => w j.castSucc) with
    | none => exact ⟨Fin.last n,by simpa [he,advance] using h⟩
    | some a =>
      obtain rfl : a = z := by simpa [he,advance] using h
      obtain ⟨j,hj⟩ := ih he
      exact ⟨j.castSucc,hj⟩

abbrev State (I A : Type*) := List (I × Guarded (Offer A))

def initial (l : List I) : State I A := l.map fun i => (i,none)

variable (f : ∀ i, B i → Guarded (Offer A))

def tick (s : State I A) (w : ∀ i, B i) : State I A :=
  s.map fun p => (p.1,advance (f p.1) p.2 (w p.1))

def history (l : List I) : (n : ℕ) → (Fin n → ∀ i, B i) → State I A
  | 0, _ => initial l
  | n+1, w => tick f (history l n (fun j => w j.castSucc)) (w (Fin.last n))

def round (n : ℕ) (w : Fin n → ∀ i, B i) (i : I) := first (f i) n (fun j => w j i)

theorem history_eq (l : List I) (n : ℕ) (w : Fin n → ∀ i, B i) :
    history f l n w = l.map (fun i => (i,round f n w i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [history,ih,tick,List.map_map]
    rfl

theorem tick_length (s : State I A) (w : ∀ i, B i) : (tick f s w).length = s.length :=
  List.length_map _

def finish (s : State I A) := s.foldr (fun p t => merge p.2 t) (some none)

def read (l : List I) (n : ℕ) (w : Fin n → ∀ i, B i) := finish (history f l n w)

theorem read_eq (l : List I) (n : ℕ) (w : Fin n → ∀ i, B i) :
    read f l n w = select (round f n w) l := by
  rw [read,history_eq]
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [select,← ih]
    rfl

#print axioms first_none
#print axioms first_at
#print axioms history_eq
#print axioms read_eq
end KiwiLean.R412.PrivateGrid.Arena
