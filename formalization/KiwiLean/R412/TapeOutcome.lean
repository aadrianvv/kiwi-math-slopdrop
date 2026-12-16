import KiwiLean.R412.KitSupply
import KiwiLean.R412.ForestAligned
import KiwiLean.R412.ClockKernelProbability

/-!
# R412: the terminal record of the tape-driven algorithm

The returned LP point and tower themselves are used to reconstruct
the trial. No replacement by a merely existential successful run
is needed. The precision and row-inspection bounds use the exact
sheet size and height.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 900000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Scheme
open Adaptive Adaptive.ExactLP Bump Bump.Exact Bump.Clock.ExactClock

variable {X J I : Type*} {B L E : Type} [Fintype L] [Fintype X] [Fintype E]
  [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L] {R : Scheme X J I B L E}
  [DecidableEq X]

namespace Program

variable (R)

abbrev steps := RandomClock.attempts (Fintype.card X) R.M R.N R.sheet.size

abbrev Tape := RandomClock.Tape X R.M R.N R.sheet.size (steps R)

abbrev Result := Progress (Tower X R.M) R.sheet.size

omit [Fintype L] [Fintype E] [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L]
    [DecidableEq X] in
theorem pos (x : X) : 0 < R.M :=
  Nat.mul_pos (by decide)
    (ScaleTable.depth_pos R.b (Fintype.card_pos_iff.mpr ⟨x⟩))

def run (x : X) : Tape R → Option (Result R) :=
  RandomClock.solve (R.sheet.matrix R.sheet.indices) univ.toList (Tests.blockBits R.enc)
    (R.sheet.coor R.sheet.indices) univ.toList (R.tables.kit R.M) x (pos R x) (steps R)

def limit := lpInspections R.sheet.size (R.sheet.height R.sheet.size)
  (R.sheet.height R.sheet.size) (Tests.blockBits R.enc) (cutBound R.N (Fintype.card X))

def Denotes (s : Result R) (T : R.Trial) :=
  T.y = s.x ∧ s.found = some T.W.tower ∧ T.W.tower.SelfNamed

structure Performs (x : X) : Prop where
  half : 2*PrivateGrid.mass (fun u => run R x u = none) ≤ Fintype.card (Tape R)
  expected : ∃ t : ℝ, HasSum (PrivateGrid.rejectPrefix (fun u => run R x u = none)) t ∧ t ≤ 2
  success : ∃ u s, run R x u = some s
  output : ∀ u s, run R x u = some s → s.charge ≤ limit R ∧ ∃ T : R.Trial, Denotes R s T

variable {R}

theorem denotes (H : R.Checks) (s : Result R)
    (hy : (R.sheet.matrix R.sheet.indices).feasible s.x)
    (hp : Precision s.x (solutionBits R.sheet.size (R.sheet.height R.sheet.size)
      (Tests.blockBits R.enc) (cutBound R.N (Fintype.card X))))
    {A : Tower X R.M} (ha : s.found = some A)
    (h : RandomClock.Passed (R.tables.kit R.M)
      (R.sheet.Aligned R.sheet.indices R.aux R.b) s.x A) : ∃ T : R.Trial, Denotes R s T := by
  obtain ⟨C,W,_,O,_,_,hw,h₀,rfl,hn,hpass⟩ := h
  have hz : ∀ u v, pdist (W.previous 0) u v = 0 := fun u v => by rw [h₀]; rfl
  obtain ⟨D,hj⟩ := O.final_choice R.plan H.paths W
  exact ⟨⟨s.x,W,hy,hp,C,O,hw,hz,hpass,D,hj⟩,rfl,ha,hn⟩

private theorem some_of_half {Ω A : Type*} [Fintype Ω] [Nonempty Ω]
    (f : Ω → Option A)
    (h : 2*PrivateGrid.mass (fun u => f u = none) ≤ Fintype.card Ω) :
    ∃ u s, f u = some s := by
  by_contra! hne
  have hn (u : Ω) : f u = none := by
    cases he : f u with
    | none => rfl
    | some s => exact (hne _ _ he).elim
  have hp : (0:ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  simp only [PrivateGrid.mass,hn,filter_true,card_univ] at h
  linarith

theorem performs_of_output {x : X}
    (h : 2*PrivateGrid.mass (fun u => run R x u = none) ≤ Fintype.card (Tape R))
    (h' : ∀ u s, run R x u = some s → s.charge ≤ limit R ∧ ∃ T : R.Trial, Denotes R s T) :
    Performs R x :=
  ⟨h,PrivateGrid.expected_draws _ h,some_of_half _ h,h'⟩

end Program
end KiwiLean.R412.Routing.Scheme
