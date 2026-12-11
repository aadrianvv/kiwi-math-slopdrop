import KiwiLean.WestDiagonal.WestProfileLeaves

namespace KiwiLean.Wave56_7

/-- The original evaluator with the query program made explicit. -/
def restartProfile (P : GapProgram Bool) (p : Array (Option Nat)) :
    Nat → List (Array (Option Nat))
  | 0 => []
  | k+1 =>
    match P.eval p with
    | .ok true => [p]
    | .ok false => []
    | .error i => (List.range 4).flatMap (fun j => restartProfile P (p.set! i (some j)) k)

theorem restartProfile_program (o : List Nat) (p : Array (Option Nat)) (k : Nat) :
    restartProfile (programBad o) p k = profileLeafStates o p k := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [restartProfile,profileLeafStates,programBad_eval]
    cases h : profileBad o p with
    | ok b => cases b <;> rfl
    | error i => simp [ih]

theorem restartProfile_query_known {p : Array (Option Nat)} {i v : Nat}
    (c : Nat → GapProgram Bool) (hV : p[i]?.join=some v) (k : Nat) :
    restartProfile (.query i c) p k = restartProfile (c v) p k := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [restartProfile,restartProfile,GapProgram.eval,(profileGap_ok_iff _ _ _).mpr hV]
    dsimp only
    cases he : (c v).eval p with
    | ok b => cases b <;> rfl
    | error j =>
      have H := GapProgram.eval_error_leaves_none (c v) he
      have hne : j≠i := by rintro rfl; rw [hV] at H; contradiction
      simp only [List.flatMap]
      congr 1
      apply List.map_congr_left
      intro a _
      apply ih
      simpa [Array.getElem?_setIfInBounds_ne hne] using hV

private theorem profileSet_outside {p : Array (Option Nat)} {i : Nat} (hi : ¬ i<p.size)
    (a : Nat) : p.setIfInBounds i (some a) = p := by
  simp [Array.setIfInBounds,hi]

theorem restartProfile_query_outside {p : Array (Option Nat)} {i : Nat}
    (c : Nat → GapProgram Bool) (hi : ¬ i<p.size) (k : Nat) :
    restartProfile (.query i c) p k = [] := by
  have E : profileGap p i = .error i := by
    apply (profileGap_error_iff _ _ _).mpr
    have H : p[i]?=none := by simp [hi]
    simp [H]
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [restartProfile,GapProgram.eval,E,profileSet_outside hi,ih]

/-- Continue from the suspended query instead of replaying the
classifier's already-known prefix after every newly assigned gap. -/
def fastProfileLeaves : GapProgram Bool → Array (Option Nat) → Nat →
    List (Array (Option Nat))
  | .done b, p, k => if k=0 then [] else if b then [p] else []
  | .query i c, p, k =>
    if k=0 then [] else
    match p[i]?.join with
    | some v => fastProfileLeaves (c v) p k
    | none => if i<p.size then
        (List.range 4).flatMap (fun j => fastProfileLeaves (c j) (p.set! i (some j)) (k-1))
      else []

theorem fastProfileLeaves_eq (P : GapProgram Bool) (p : Array (Option Nat)) (k : Nat) :
    fastProfileLeaves P p k = restartProfile P p k := by
  induction P generalizing p k with
  | done b =>
    cases k <;> cases b <;> rfl
  | query i c ih =>
    cases k with
    | zero => simp [fastProfileLeaves,restartProfile]
    | succ k =>
      cases E : p[i]?.join with
      | some v =>
        rw [restartProfile_query_known c E]
        simpa [fastProfileLeaves,E] using ih v p (k+1)
      | none =>
        by_cases H : i<p.size
        · rw [fastProfileLeaves]
          simp only [Nat.succ_ne_zero,ite_false,E,ite_eq_left H,Nat.add_sub_cancel]
          rw [restartProfile,GapProgram.eval,(profileGap_error_iff _ _ _).mpr ⟨E,rfl⟩]
          simp only [List.flatMap]
          congr 1
          apply List.map_congr_left
          intro j hj
          rw [ih]
          have J : (p.set! i (some j))[i]?.join=some j := by
            simp [Array.getElem?_setIfInBounds_self_of_lt H]
          exact (restartProfile_query_known c J k).symm
        · rw [restartProfile_query_outside c H]
          simp [fastProfileLeaves,H]

theorem fastProfileStates_eq (o : List Nat) (p : Array (Option Nat)) (k : Nat) :
    fastProfileLeaves (programBad o) p k = profileLeafStates o p k := by
  rw [fastProfileLeaves_eq,restartProfile_program]

def fastAllProfileWeights : List ProfileWeight :=
  markerWords.flatMap (fun o => (fastProfileLeaves (programBad o) (Array.replicate 9 none) 10).map
    (profileWeight o))

theorem fastAllProfileWeights_eq : fastAllProfileWeights = allProfileLeaves := by
  unfold fastAllProfileWeights allProfileLeaves
  simp_rw [fastProfileStates_eq,profileLeafStates_weights]

#print axioms fastAllProfileWeights_eq
end KiwiLean.Wave56_7
