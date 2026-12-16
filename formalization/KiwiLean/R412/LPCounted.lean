import KiwiLean.R412.LPStored
import KiwiLean.R412.LPDecisionBudget

/-!
# R412: the executable decision procedure with row-test accounting

The nested loop count includes every failed pass and the explicit
end-of-pass check. Each pass stores the newly rescaled matrix before
starting its next normalization. No dependence on an optimal point
or feasibility margin beyond the fixed input-size budget.
-/

set_option autoImplicit false
namespace KiwiLean.R412.Adaptive.Rescale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

def countedScan (o : List ι) (L K : ℕ) :
    ℕ → (ι → Point m) → Option (Point m) × ℕ
  | 0, _ => (none,0)
  | f+1, a =>
    let b := cache o (fun i => normalized L (a i))
    let p := countedRun b o (passes (Fintype.card ι) K)
    let r := countedBad b p.1.1 o
    let used := p.2+r.2
    match r.1 with
    | none => (some p.1.1,used)
    | some i =>
      let w := store (rounded K (b (pivot o p.1.2 i)))
      let a' := cache o (fun j => shrink w (a j))
      let z := countedScan o L K f a'
      (z.1.map (fun x => store (shrink w x)),used+z.2)

variable {o : List ι}

theorem countedScan_spec (ho : ∀ i, i ∈ o) (L K f : ℕ) (a : ι → Point m) :
    (countedScan o L K f a).1 = scan o L K f a ∧
    (countedScan o L K f a).2 ≤ f * ((passes (Fintype.card ι) K + 1) * o.length) := by
  induction f generalizing a with
  | zero => simp [countedScan,scan]
  | succ f ih =>
    let b := fun i => normalized L (a i)
    let T := passes (Fintype.card ι) K
    have hc : (countedRun b o T).2 + (countedBad b (run b o T).1 o).2 ≤
        (T+1)*o.length := by
      rw [Nat.succ_mul]
      exact Nat.add_le_add (countedRun_spec ..).2 (countedBad_spec ..).2
    rw [countedScan,scan,Nat.succ_mul f,add_comm (f*_ : ℕ)]
    simp only [cache_eq ho,stored,(countedRun_spec _ _ _).1,(countedBad_spec _ _ _).1]
    split
    · next he =>
      rw [he]
      exact ⟨rfl,hc.trans (Nat.le_add_right ..)⟩
    · next i he =>
      rw [he]
      exact ⟨by rw [(ih _).1],Nat.add_le_add hc (ih _).2⟩

#print axioms countedScan_spec
end KiwiLean.R412.Adaptive.Rescale

namespace KiwiLean.R412.Adaptive.ExactLP
open Rescale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

def countedDecision (P : System ι m) (o : List ι) (s : ℕ) : Bool × ℕ :=
  let L := budget m (Fintype.card ι) s
  let K := outerCount m (Fintype.card ι) s
  let p := countedScan (rows o m) L K K (cache (rows o m) (matrix P s))
  (p.1.isSome,p.2)

def testCount (m n ℓ s : ℕ) :=
  outerCount m n s * ((innerCount m n s + 1) * (ℓ + (m+1+(m+1))))

theorem countedDecision_spec {o : List ι} (ho : ∀ i, i ∈ o) (P : System ι m) (s : ℕ) :
    (countedDecision P o s).1 = decision P o s ∧
    (countedDecision P o s).2 ≤ testCount m (Fintype.card ι) o.length s := by
  let L := budget m (Fintype.card ι) s
  let K := outerCount m (Fintype.card ι) s
  have hh := countedScan_spec (rows_cover ho) L K K (matrix P s)
  rw [card_rows,rows_length] at hh
  simp only [countedDecision,cache_eq (rows_cover ho),decision,strictLP,card_rows]
  exact ⟨congrArg Option.isSome hh.1,hh.2⟩

#print axioms countedDecision_spec
end KiwiLean.R412.Adaptive.ExactLP
