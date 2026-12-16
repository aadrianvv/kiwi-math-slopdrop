import KiwiLean.R412.DualRefine

/-!
# R412 §9: finite search despite adaptive/random carrier choices

The test may carry arbitrary history or a random tape. It reports
either acceptance or a new inequality and state. No separation over
all possible lists is required. A fixed witness valid for every
reported inequality rules out exhaustion of the explicit search
budget, independently of the changing choices.
-/

set_option autoImplicit false

namespace KiwiLean.R412.Adaptive

variable {m A : ℕ} {S : Type*}

def outer (m A : ℕ) := 2048*m*A^2+1

def search (lp : Point m → Point m) (test : S → Point m → Option (Point m × S))
    (A : ℕ) : ℕ → S → Point m → Option (S × Point m)
  | 0, _, _ => none
  | fuel+1, s, y =>
    match test s y with
    | none => some (s,y)
    | some (a,s') =>
      match correct lp A (target y a A) (inner m A) y with
      | none => none
      | some y' => search lp test A fuel s' y'

theorem outer_budget (m : ℕ) (hA : 0 < A) :
    16*(m:ℚ) < outer m A * (2*tolerance A) := by
  have hh : (2048*(m:ℚ)*A^2)*(2*tolerance A) = 16*m := by
    unfold tolerance
    field_simp
    ring
  have he : 0 < tolerance A := by unfold tolerance; positivity
  unfold outer
  push_cast
  linarith

variable {P : Point m → Prop} {lp : Point m → Point m}
  {test : S → Point m → Option (Point m × S)} {w y : Point m}

/-- Validity for the *reported* inequality. No condition is imposed
when the current point passes the tests. -/
def Valid (P : Point m → Prop) (test : S → Point m → Option (Point m × S))
    (A : ℕ) (w : Point m) :=
  ∀ s y a s', P y → test s y = some (a,s') → Failed A y a w

theorem finite_search (H : LinearOracle P lp) (hm : 0 < m) (hA : 0 < A)
    (hw : P w) (ht : Valid P test A w) (fuel : ℕ) (s : S) (hy : P y)
    (hb : sq y w < fuel * (2*tolerance A)) :
    ∃ s' y', search lp test A fuel s y = some (s',y') ∧ P y' ∧ test s' y' = none := by
  induction fuel generalizing y s with
  | zero =>
    rw [Nat.cast_zero,zero_mul] at hb
    exact (hb.not_ge (sq_nonnegative y w)).elim
  | succ n ih =>
    rw [search]
    cases he : test s y with
    | none => exact ⟨s,y,rfl,hy,he⟩
    | some output =>
      obtain ⟨a,u⟩ := output
      obtain ⟨b,hb',hp,hh⟩ := H.restart hm hA hy hw (ht _ _ _ _ hy he)
      simp only [hb']
      rw [Nat.cast_succ,add_mul,one_mul] at hb
      exact ih u hp (by linarith)

theorem adaptive_success (H : LinearOracle P lp) (hm : 0 < m) (hA : 0 < A)
    (hw : P w) (ht : Valid P test A w) (s : S) (hy : P y) :
    ∃ s' y', search lp test A (outer m A) s y = some (s',y') ∧ P y' ∧ test s' y' = none :=
  finite_search H hm hA hw ht _ s hy ((box_bound (H.bounded y hy) (H.bounded w hw)).trans_lt
    (outer_budget m hA))

end KiwiLean.R412.Adaptive
