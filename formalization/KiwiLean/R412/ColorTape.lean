import KiwiLean.R412.RationalScales
import KiwiLean.R412.PartitionTape

/-!
# R412: the simultaneous profile and carrier color tables

Each color partition gets its own finite tape. Failure is bounded by
a union over the polynomially many slots. The bound is uniform over
the actual preceding history.
-/

set_option autoImplicit false
namespace KiwiLean.R412.Bump.Exact.Layer
open Shifts Shifts.Exact PrivateGrid

variable {X J : Type*} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]
  {M k T : ℕ} (Q : Layer X J) (v a : ℚ) (vertices : List X) (hm : 0 < M)

abbrev Coins (X J : Type*) (M T : ℕ) := Option J → Tape X M T

def table : Option J → X → X → ℚ
  | none => Q.profile
  | some t => Q.path t

def scale (a v : ℚ) : Option J → ℚ
  | none => v
  | some _ => a/2

def item (i : Option J) (w : Tape X M T) :=
  takeFirst (Q.table i) (scale a v i) vertices hm w

def color (w : Coins X J M T) : Option (Colors X J M) :=
  let f := fun i => Q.item v a vertices hm i (w i)
  if h : ∀ i, (f i).isSome then
    some ⟨((f none).get (h none)).colors,fun j => ((f (some j)).get (h (some j))).colors⟩
  else none

variable {Q v a vertices hm} {L : Level X J}

omit [DecidableEq J] in
theorem Models.color_spec (H : Q.Models L) (hv : ∀ x, x ∈ vertices)
    {w : Coins X J M T} {c : Colors X J M}
    (hc : Q.color v a vertices hm w = some c) : L.valid c v a := by
  let f := fun i => Q.item v a vertices hm i (w i)
  have he (i : Option J) (h : (f i).isSome) : f i = some ((f i).get h) :=
    (Option.some_get h).symm
  simp only [color] at hc
  split at hc
  · next h =>
    obtain rfl := Option.some.inj hc
    refine ⟨(takeFirst_spec H.profile hv (he none (h none))).1,fun t => ?_⟩
    have hh := (takeFirst_spec (H.path t) hv (he (some t) (h (some t)))).1
    change Partitions _ ((a/2:ℚ):ℝ) _ _ at hh
    rw [Rat.cast_div,Rat.cast_ofNat] at hh
    exact hh
  contradiction

theorem Models.color_failure (H : Q.Models L) (hv : ∀ x, x ∈ vertices)
    (hu : 0 < v) (ha : 0 < a) (hk : 1 ≤ k) (hn : 2*Fintype.card X ≤ 2^k)
    (hm : 0 < 4096*k) (T : ℕ) :
    prob (fun w : Coins X J (4096*k) T => Q.color v a vertices hm w = none) ≤
      (Fintype.card (Option J):ℝ)*(1/2)^T := by
  let F (i : Option J) (w : Coins X J (4096*k) T) :=
    Q.item v a vertices hm i (w i) = none
  refine le_trans (prob_mono ?_) (union_estimate F ?_)
  · intro w hw
    by_contra! h
    have he (i : Option J) : (Q.item v a vertices hm i (w i)).isSome :=
      Option.isSome_iff_ne_none.mpr (h i)
    simp only [color,dite_eq_left he] at hw
    contradiction
  intro i
  unfold F
  rw [prob_at (fun u : Tape X (4096*k) T => Q.item v a vertices hm i u = none) i]
  cases i with
  | none => exact tape_failure H.profile hv hu hk hn hm T
  | some t => exact tape_failure (H.path t) hv (show 0 < a/2 by positivity) hk hn hm T

#print axioms Models.color_spec
#print axioms Models.color_failure
end KiwiLean.R412.Bump.Exact.Layer
