import KiwiLean.R412.GuardBudget
import KiwiLean.R412.GuardTape
import KiwiLean.R412.RoundSuccess

/-!
# R412: the last-stage guard on every terminal report

Only the shielded relation can ask for more randomness. All
numerical premises of the concentration bound are checked.
A missing structural premise is excluded by the way the cut
catalogue is compiled, not by inspecting the geometric witness.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 550000
namespace KiwiLean.R412.Perturbation.Exact.Menu
open Adaptive Bump Bump.Exact PrivateGrid Shifts.Exact

variable {X I E A L : Type*} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
    [Fintype A] {M N m l k : ℕ} {n : E → ℕ}
    (Z : Menu X I E A) (B : Tables X I L E N m n) (aux : Finset X)
    (s : Report X E M m)

def bins (l : ℕ) : Bins X E A where
  names := Z.names
  width := Z.width
  S := s.S
  aux := aux
  d := s.d
  w i := weight B.labels Z.label s.d (Z.width i)
  C := 100*B.b^2*(1+ampScale Z.Δ M)
  B := density M N (Fintype.card E) B.b Z.Δ * B.K
  limit := Z.ceilingQ B M l

def tryGrid (c : Paint X l M) (σ : Slots X E l M → Fin k) : Guarded (Accepted X E M m l k) :=
  let Z₀ := Z.bins B aux s l
  if Z.extras = aux.card ∧ Z₀.permit l M k = true then
    if Z₀.crowded c σ then none else some (some ⟨s,c,σ⟩)
  else some none

omit [DecidableEq E] in
theorem bins_limit (l : ℕ) (he : Z.extras = aux.card) :
    let Q := Z.bins B aux s l
    (Q.limit:ℝ) = 4*Tuples.budget (M*Q.C) Q.B l
      (Fintype.card A) (Fintype.card X) Q.aux.card := by
  intro Q
  simp only [Q,bins,ceilingQ,limit_eq,he,separationFactor,Rat.cast_mul,Rat.cast_add,
    Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat]

theorem tryGrid_retry [Nonempty E] [Nonempty X] [NeZero k]
    (he : ∀ i, (Z.names i).Legal)
    {D : PseudoMetricSpace X} (hd : Scores s.d D) (W : Series D l M) :
    prob (fun σ : Slots X E l M → Fin k => Z.tryGrid B aux s W.color σ = none) ≤ 1/2 := by
  by_cases h : Z.extras = aux.card ∧ (Z.bins B aux s l).permit l M k = true
  · have hh := (Z.bins B aux s l).retry (k := k) he h.2 (Z.bins_limit B aux s l h.1) hd W
    simpa [tryGrid,h] using hh
  simp [tryGrid,h,prob,PrivateGrid.mass]

theorem tryGrid_eq (he : Z.extras = aux.card) (hp : (Z.bins B aux s l).permit l M k = true)
    (c : Paint X l M) (σ : Slots X E l M → Fin k)
    (h : ∀ i x y, (Z.bins B aux s l).share c i σ x y =
      (Z.names i).sharing s.S s.d c (Z.width i) σ x y) :
    Z.tryGrid B aux s c σ = (Z.filterGrid B s c σ).map some := by
  have hh : (Z.bins B aux s l).crowded c σ = Z.fails B s c σ := by
    unfold Bins.crowded fails check Perturbation.Exact.over bill
    simp only [h]
    rfl
  simp only [tryGrid,ite_eq_left (And.intro he hp),hh,filterGrid]
  split <;> rfl

#print axioms tryGrid_retry
#print axioms tryGrid_eq
end KiwiLean.R412.Perturbation.Exact.Menu
