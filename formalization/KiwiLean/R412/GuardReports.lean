import KiwiLean.R412.GuardDecision
import KiwiLean.R412.RationalRound

/-!
# R412: the guarded LP reports and fresh dyadic partition batches

Check the realized terminal pseudometric before drawing the fresh
batches. A rejection because no point or no metric was obtained
is terminal, while a genuine padding failure must repeat.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 650000
namespace KiwiLean.R412.Perturbation.Exact.Menu
open Adaptive Adaptive.ExactLP Bump Bump.Exact PrivateGrid Shifts.Exact

variable {X I E A L ι : Type*} [Fintype X] [DecidableEq X] [Fintype E]
    [Fintype ι] [DecidableEq ι] {j M N m l T t : ℕ} {n : E → ℕ}
    (Z : Menu X I E A) (B : Tables X I L E N m n)
    (P : System ι m) (o : List ι) (b : ℕ) (x : X)

def tryGenerate (l : ℕ) (hm : 0 < M) (u : RandomClock.Tape X M N m T) :
    Guarded (Report X E M m) :=
  (RandomClock.guarded P o b B.coor B.vertices (B.kit M) x hm T u).map
    fun a => a.bind fun s => s.found.map (Z.report B l s)

theorem tryGenerate_retry (hm : 0 < 4096*j) (hj : 1 ≤ j) (hn : 2*Fintype.card X ≤ 2^j)
    (ht : RandomClock.attempts (Fintype.card X) (4096*j) N m ≤ T) :
    prob (fun u : RandomClock.Tape X (4096*j) N m T =>
      Z.tryGenerate B P o b x l hm u = none) ≤ 1/2 := by
  simp only [tryGenerate,Option.map_eq_none_iff]
  exact RandomClock.guarded_failure P o b B.coor B.vertices (B.kit _) x hm hj hn ht

theorem tryGenerate_eq (hm : 0 < M) (u : RandomClock.Tape X M N m T)
    (he : RandomClock.guarded P o b B.coor B.vertices (B.kit M) x hm T u =
      (RandomClock.solveFull P o b B.coor B.vertices (B.kit M) x hm T u).map some)
    (hf : ∀ a, RandomClock.solveFull P o b B.coor B.vertices (B.kit M) x hm T u = some a →
        ∃ s, a.found = some s) :
    Z.tryGenerate B P o b x l hm u = (Z.generate B l P o b x hm u).map some := by
  rw [tryGenerate,he,generate]
  cases h : RandomClock.solveFull P o b B.coor B.vertices (B.kit M) x hm T u with
  | none => rfl
  | some a =>
    obtain ⟨s,hs⟩ := hf a h
    simp only [Option.bind,Option.map_some,hs]

def tryPaint (hm : 0 < M) (s : Option (Report X E M m)) (v : Blocks X l M t) :
    Guarded (Paint X l M) :=
  match s with
  | none => some none
  | some a =>
    if metricOK a.d then (paint a.d B.vertices hm v).map some else some none

omit [Fintype E] in
theorem tryPaint_retry (hm : 0 < 4096*j) (hv : ∀ y, y ∈ B.vertices)
    (hj : 1 ≤ j) (hn : 2*Fintype.card X ≤ 2^j) (ht : 2*(l+4) ≤ t)
    (s : Option (Report X E (4096*j) m)) :
    prob (fun v : Blocks X l (4096*j) t => tryPaint B hm s v = none) ≤ 1/2 := by
  cases s with
  | none => simp [tryPaint,prob,PrivateGrid.mass]
  | some a =>
    by_cases h : metricOK a.d = true
    · obtain ⟨_,hd⟩ := (metricOK_iff _).mp h
      simp only [tryPaint,ite_eq_left h,Option.map_eq_none_iff]
      exact (paint_failure hd hv hj hn hm l t).trans (finite_budget t ht)
    simp [tryPaint,h,prob,PrivateGrid.mass]

#print axioms tryGenerate_retry
#print axioms tryGenerate_eq
#print axioms tryPaint_retry
end KiwiLean.R412.Perturbation.Exact.Menu
