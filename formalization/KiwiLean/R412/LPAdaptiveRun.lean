import KiwiLean.R412.LPAdaptiveCharges

/-!
# R412: the adaptive search with measured LP row inspections

On an arbitrary stream of bounded cuts, one can retain the LP work
counter even on failure. This permits worst-case accounting before
any geometric argument guarantees success of the true guess.
-/

set_option autoImplicit false
namespace KiwiLean.R412.Adaptive.ExactLP

variable {m n b A r f C : ℕ} {S : Type*} {x : Point m}
  {P : Point m → Prop} {lp : Point m → Point m} {meter : Point m → Point m × ℕ}

def measuredSearch (meter : Point m → Point m × ℕ)
    (test : S → Point m → Option (Point m × S)) (A : ℕ) :
    ℕ → S → Point m → Option (S × Point m) × ℕ
  | 0, _, _ => (none,0)
  | f+1, s, x =>
    match test s x with
    | none => (some (s,x),0)
    | some (a,t) =>
      let y := measuredCorrect meter A (target x a A) (inner m A) x
      match y.1 with
      | none => (none,y.2)
      | some z =>
        let h := measuredSearch meter test A f t z
        (h.1,y.2+h.2)

variable {test : S → Point m → Option (Point m × S)}

def BoundedCuts (test : S → Point m → Option (Point m × S)) (A : ℕ) :=
  ∀ s x a t, test s x = some (a,t) → ∀ i, Short A (a i)

theorem search_charge (H : Ledger P lp meter n b A C) (ht : BoundedCuts test A)
    (X : Position P n b A r x) (hr : r+f*inner m A ≤ total m A) (s : S) :
    (measuredSearch meter test A f s x).1 = search lp test A f s x ∧
    (measuredSearch meter test A f s x).2 ≤ f*inner m A*C := by
  induction f generalizing r x s with
  | zero => simp [measuredSearch,search]
  | succ f ih =>
    rw [measuredSearch,search]
    cases he : test s x with
    | none => exact ⟨rfl,Nat.zero_le _⟩
    | some p =>
      obtain ⟨a,t⟩ := p
      rw [Nat.succ_mul] at hr
      have hz := target_short (X.bits H (by omega)) (ht s x a t he)
      obtain ⟨hy,hc,hw⟩ := correct_charge H X (show r+inner m A ≤ total m A by omega) hz
      simp only [hy]
      rw [Nat.succ_mul,add_mul,add_comm (f*_ * C)]
      cases hy' : correct lp A (target x a A) (inner m A) x with
      | none => exact ⟨rfl,hc.trans (Nat.le_add_right ..)⟩
      | some z =>
        obtain ⟨h₁,h₂⟩ := ih (hw z hy') (by omega) t
        exact ⟨h₁,Nat.add_le_add hc h₂⟩

def measured (meter : Point m → Point m × ℕ)
    (test : S → Point m → Option (Point m × S)) (A : ℕ) (s : S) :=
  let v := meter (fun _ => 0)
  let p := measuredSearch meter test A (outer m A) s v.1
  (p.1,v.2+p.2)

theorem measured_spec (H : Ledger P lp meter n b A C) (ht : BoundedCuts test A) (s : S) :
    (measured meter test A s).1 =
      search lp test A (outer m A) s (lp (fun _ => 0)) ∧
    (measured meter test A s).2 ≤ (total m A+1)*C := by
  have hh := H.count (fun _ => 0) (fun _ => Short.zero)
  have he : Position P n b A 0 (lp (fun _ => 0)) :=
    ⟨H.oracle.feasible _,by simpa [iterBound] using H.encoding (fun _ => 0)⟩
  have hc := search_charge H ht he (f := outer m A) (by simp [total]) s
  rw [measured,Nat.succ_mul,add_comm (total m A * C)]
  simp only [hh.1]
  exact ⟨hc.1,Nat.add_le_add hh.2 hc.2⟩

#print axioms measured_spec
end KiwiLean.R412.Adaptive.ExactLP
