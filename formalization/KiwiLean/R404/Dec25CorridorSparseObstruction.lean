import KiwiLean.R404.Dec23NegativeShellPivots
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A finite panel of tested shells, each carrying a balanced two-by-two
obstruction. Cost is proportional to the number of tested gates, not
to area or a mesh-site count. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Corridor
open Set MeasureTheory ArmMenger KiwiLean.R398
open scoped Classical BigOperators

theorem flip_balanced (u:Config)(z:Site)(r h:ℕ):
    shellArms 2 (flipColors u) z r h ↔ shellArms 2 u z r h:=by
  simp only [split_shell_colors,flip_twice]
  exact and_comm

theorem finite_gate_mass (p:Icc (0:ℝ) 1)(G:Finset Site)(s t:ℕ){v:ℝ}
    (four:∀i∈G,(siteLaw p).real {u | shellArms 2 u i s t}≤v):
    (siteLaw p).real (⋃ i:{i // i∈G},{u | shellArms 2 u i.val s t}) ≤ G.card*v:=by
  calc _ ≤ ∑i:{i // i∈G},(siteLaw p).real ({u | shellArms 2 u i.val s t}):=measureReal_iUnion_fintype_le _
       _ ≤ ∑_i:{i // i∈G},v:=Finset.sum_le_sum (fun i _=>four i.1 i.2)
       _ = (G.card:ℝ)*v:=by simp

#print axioms flip_balanced
#print axioms finite_gate_mass
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Corridor
end


