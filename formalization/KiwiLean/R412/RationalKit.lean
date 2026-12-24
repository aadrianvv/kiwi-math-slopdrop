import KiwiLean.R412.RationalAlignment

/-!
# R412: the exact rational kit for every feasible aligned clock

The same static tables work for every LP point. A real semantic
clock aligned with this point has exactly the profile and block
tests computed by the rational evaluator. No extra assumption
on numeric precision or uniqueness of minimizing routes is used.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset

namespace KiwiLean.R412.Bump.Exact
open Threshold Shifts.Exact
open Adaptive Parameters

namespace Tables.Matches

variable {X I B L E : Type*} [Fintype L] [DecidableEq L] [Fintype X]
  {N M m : ℕ} {aux : X → Prop} {b : ℝ} {S : Sheet X I B L E N}
  {J : S.Columns ↪ Fin m} {y : Point m} {C : Clock X I M N m}
  {T : Tables X I L E N m S.steps}
  [DecidableEq X] (H : T.Matches J aux b) (O : S.Aligned J aux b y C)

include H O

theorem profile_eq (j : ℕ) (hj : j ≤ N) : Scores (T.profile M y j) (C.profile j) := by
  let i : Fin (N+1) := ⟨j,Nat.lt_succ_of_le hj⟩
  obtain ⟨V,hπ,_,hp,hc⟩ := O.exactChain i
  have hB := H.board_eq O i hp hc
  rw [profile,dite_eq_left hj]
  refine hB.profile_eq H.b_eq hπ ?_
  intro e
  rw [hc]
  exact H.normalized_eq O i e

omit [DecidableEq X] in
theorem blocked_eq (j : ℕ) (hj : j ≤ N) : T.blocked M y j = C.blocked j := by
  let i : Fin (N+1) := ⟨j,Nat.lt_succ_of_le hj⟩
  obtain ⟨V,_,hm,hp,hc⟩ := O.exactChain i
  have hB := H.board_eq O i hp hc
  have hd (e : E) : Scores (T.strip y i e).d (V.chain e).metric := by
    rw [hc]
    exact (H.strip_eq O i e).d
  have hh := hB.mask_eq hd (T.lambda M)
  rw [H.lambda_eq,← hm] at hh
  rw [blocked,dite_eq_left hj]
  exact hh

theorem models : (T.kit M y).Models C := by
  refine ⟨O.values.symm,H.coor.trans O.coor.symm,H.vertices.trans O.vertices.symm,?_,?_,?_,?_,
    H.profile_eq O,H.blocked_eq O⟩
  · rw [O.labels]
    exact H.labels
  · change (T.K:ℝ) = _
    rw [H.K,O.K_eq]
  · exact H.b_eq.trans O.b_eq.symm
  · intro j _
    change (T.scale j:ℝ) = _
    rw [O.scales,H.scale]

end Tables.Matches
end KiwiLean.R412.Bump.Exact
