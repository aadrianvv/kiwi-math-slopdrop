import KiwiLean.R412.SearchTerminalNameCost
import KiwiLean.R412.SearchTerminalRateCost
import KiwiLean.R412.SearchTerminalChannel

/-! Explicit fixed-depth word budgets for actual initial and global
coordinates, and the final initial-plus-signed-noise arithmetic. -/
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
open Adaptive

theorem terminalSign_bound (reverse : Bool×ℕ) (W K : ℕ) (hW : 3≤W) (hK : reverse.2≤K) :
    PaidBound (growW W) (growK W K) (terminalSign reverse) := by
  constructor
  · have A : Within 3 (1:ℚ):=by norm_num [Within]
    have B : Within 3 (-1:ℚ):=by norm_num [Within]
    change (if reverse.1 then bitsOf (-1) else bitsOf 1).width≤_
    split
    · exact (bitsOf_width B).trans (by unfold growW;omega)
    · exact (bitsOf_width A).trans (by unfold growW;omega)
  · change reverse.2+2≤_
    unfold growK terminalCompareBill;omega

theorem terminalInitial_bound (back reverse : Bool×ℕ) (a l r score : Fraction×ℕ) (W K : ℕ)
    (hW : 3≤W) (hb : back.2≤K) (hv : reverse.2≤K)
    (ha : StageBound W K 0 a) (hl : StageBound W K 0 l) (hr : StageBound W K 0 r)
    (hs : StageBound W K 0 score) :
    StageBound W K 5 (terminalInitial back reverse a l r score) := by
  have H:=terminalShift_bound back reverse a l r W K (by omega) hb hv ha hl hr
  have L:=stage_times ha hs
  have V : StageBound W K 1 (terminalSign reverse):=terminalSign_bound reverse W K hW hv
  have P:=stage_times V L
  exact stage_add H (bound_promote (bound_promote P))

theorem terminalScore_bound (initial noise : Fraction×ℕ) (reverse : Bool×ℕ) (W K : ℕ)
    (hW : 3≤W) (hv : reverse.2≤K) (hi : StageBound W K 0 initial) (hn : StageBound W K 0 noise) :
    StageBound W K 3 (terminalScore initial noise reverse) := by
  have V : StageBound W K 1 (terminalSign reverse):=terminalSign_bound reverse W K hW hv
  exact stage_add (bound_promote (bound_promote hi)) (stage_times V (bound_promote hn))

theorem terminalGlobal_bound (reverse : Bool×ℕ) (point shift : Fraction×ℕ) (W K : ℕ)
    (hW : 3≤W) (hv : reverse.2≤K) (hp : StageBound W K 0 point) (hs : StageBound W K 0 shift) :
    StageBound W K 2 (terminalGlobal reverse point shift) := by
  have V : StageBound W K 1 (terminalSign reverse):=terminalSign_bound reverse W K hW hv
  exact stage_times V (stage_sub hp hs)

#print axioms terminalInitial_bound
#print axioms terminalScore_bound
#print axioms terminalGlobal_bound
end KiwiLean.R412.BitWork
