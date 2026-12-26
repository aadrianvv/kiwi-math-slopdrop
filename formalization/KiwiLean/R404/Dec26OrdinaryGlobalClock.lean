import KiwiLean.R404.Dec26OrdinaryClockLift
import Mathlib.Algebra.Ring.Periodic

/-! Positive degree-one reparametrizations with arbitrary phase form a
group, not just homeomorphisms fixing 0. Evaluation of a reindexed
periodic loop always uses an honest time in the original [0,1]. -/
noncomputable section
namespace KiwiLean.R404.OrdinaryClock
open Set unitInterval Function
open scoped unitInterval

structure Turn where
  iso : ℝ ≃o ℝ
  advance : ∀ x : ℝ, iso (x+1)=iso x + 1
instance : CoeFun Turn (fun _ => ℝ → ℝ) := ⟨fun a => a.iso⟩

def Turn.mult (a b : Turn) : Turn :=
  ⟨b.iso.trans a.iso,fun x => (congrArg a.iso (b.advance x)).trans (a.advance _)⟩
def Turn.rev (a : Turn) : Turn := ⟨a.iso.symm,fun x => by
  apply a.iso.injective
  simp only [OrderIso.apply_symm_apply,a.advance]⟩

theorem Turn.shift_int (a : Turn) (x : ℝ) (k : ℤ) : a (x+k) = a x + k := by
  let d (u : ℝ) := a u - u
  have per : Periodic d 1 := fun u => by dsimp [d]; rw [a.advance];ring
  have obs := per.int_mul k x
  dsimp only [d] at obs
  rw [mul_one] at obs
  linarith

theorem periodic_frac (f : ℝ→α) (per : Periodic f 1) (x : ℝ) : f (fracI x) = f x := by
  have h := per.sub_int_mul_eq (x:=x) ⌊x⌋
  rwa [mul_one] at h

theorem on_frac (a : Turn) (f : ℝ→α) (per : Periodic f 1) (x : ℝ) :
    f (a (fracI x)) = f (a x) := by
  apply periodic_frac (f ∘ a) (fun u => (congrArg f (a.advance u)).trans (per _)) x

theorem extend_turn (f : I→ℝ) (cont : Continuous f) (inc : StrictMono f)
    (period : f 1=f 0+1) : ∃ a : Turn, ∀ t : I, a t=f t := by
  obtain ⟨e,restrict,adv⟩ := positive_lift f cont inc period
  exact ⟨⟨e,adv⟩,restrict⟩

#print axioms on_frac
#print axioms extend_turn
end KiwiLean.R404.OrdinaryClock
end
