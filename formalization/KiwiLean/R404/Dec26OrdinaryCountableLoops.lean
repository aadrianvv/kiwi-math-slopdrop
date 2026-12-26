
import KiwiLean.R404.Dec26OrdinaryHoneycombInterface
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Basic.Countable.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-! The actual unbounded honeycomb has only countably many finite oriented
loop candidates. Admissibility of each is determined by the two site bits
on its finitely many edges. No finite ambient box or loop-diameter cutoff. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.CCKInterface
open Set Function MeasureTheory

abbrev PeriodicPath (p : ℕ) := {a : ℤ → Step // Function.Periodic a (p+1 : ℤ)}

private def atSlot (p : ℕ) (i : ℤ) : Fin (p+1) :=
  ⟨(i % (p+1:ℤ)).toNat, by
    have low := Int.emod_nonneg i (show (p+1:ℤ) ≠ 0 by omega)
    have hi := Int.emod_lt_of_pos i (show (0:ℤ) < p+1 by omega)
    omega⟩

private theorem slot_reads (p : ℕ) (a : PeriodicPath p) (i : ℤ) :
    a.val ((atSlot p i).val : ℤ) = a.val i := by
  have pos : (0:ℤ) < p+1 := by omega
  change a.val (((i % (p+1:ℤ)).toNat : ℕ) : ℤ) = a.val i
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ pos.ne'),Int.emod_def]
  simpa only [mul_comm (p+1:ℤ), Int.cast_id] using a.property.sub_int_mul_eq (x := i) (i/(p+1))

instance (p : ℕ) : Countable (PeriodicPath p) := by
  apply Function.Injective.countable (f := fun a : PeriodicPath p => (fun j : Fin (p+1) => a.val (j.val : ℤ)))
  intro a b same
  apply Subtype.ext
  funext i
  exact (slot_reads p a i).symm.trans ((congrFun same (atSlot p i)).trans (slot_reads p b i))

abbrev LoopIndex := (p : ℕ) ×' PeriodicPath p

def allowed (i : LoopIndex) (w : Config) : Prop := IsCycle (i.1+1:ℤ) w i.2.val

theorem finite_colours (i : LoopIndex) (w : Config) :
    (∀ k : ℤ, oriented w (i.2.val k)) ↔ ∀ k : Fin (i.1+1), oriented w (i.2.val (k.val:ℤ)) := by
  refine ⟨fun all k => all _,fun all k => ?_⟩
  have z := all (atSlot i.1 k)
  simpa only [slot_reads] using z

theorem allowed_measurable (i : LoopIndex) : MeasurableSet {w : Config | allowed i w} := by
  let G := fun a : ℤ→Step => (∀ k, last (a k) = first (a (k+1))) ∧
    (∀ k j, k < j → j < k + (i.1+1:ℤ) → first (a k) ≠ first (a j))
  by_cases hg : G i.2.val
  · have eq : {w : Config | allowed i w} = ⋂ k : Fin (i.1+1),
        {w : Config | oriented w (i.2.val (k.val:ℤ))} := by
      ext w
      simp only [mem_ofPred_eq,mem_iInter]
      exact ⟨fun H => (finite_colours i w).mp H.colour,fun c =>
        ⟨by omega, i.2.property, hg.1,hg.2,(finite_colours i w).mpr c⟩⟩
    rw [eq]
    apply MeasurableSet.iInter
    intro k
    exact (measurableSet_eq_fun (measurable_pi_apply _) (measurable_const (a:=false))).inter
      (measurableSet_eq_fun (measurable_pi_apply _) (measurable_const (a:=true)))
  · have eq : {w : Config | allowed i w} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun _ h => hg ⟨h.follows,h.simple⟩
    rw [eq]
    exact MeasurableSet.empty

#print axioms allowed_measurable
end KiwiLean.R404.Triangular.GPSPlane.CCKInterface
end



