import KiwiLean.R412.WindowBudget
import KiwiLean.R412.PolylogThreshold

/-!
# R412: the number of bins intersecting a temporary ball

The distortion guess D does not enter the radius of a window: it
appears in the mass budget and in the cost of a graph-distance gap.
In particular multiplying the radius by the grid threshold does not
square the approximation ratio.
-/

set_option autoImplicit false
noncomputable section
namespace KiwiLean.R412.Routing
open Perturbation
variable {X J I E : Type*} {B Z : Type} [Fintype X] (R : Scheme X J I B Z E) {h : ℕ}

namespace Polylog

def noise (h : ℕ) : ℝ := (1+4) * part h
def amp (h : ℕ) : ℝ := 1000 * (h:ℝ)^2 * noise h
def jump (h : ℕ) : ℝ := 10 * (h:ℝ)^2 * amp h * score h
def spread (h : ℕ) : ℝ := 4 * (h:ℝ) *
  (4 * amp h * score h * (2 * center h * h + 200 * h) + 2 * noise h)
def windows (h : ℕ) : ℝ := spread h + 4 * jump h + 1
def slots (h : ℕ) : ℝ := 3 * (2 * windows h + 1)

lemma lip_bound (hn : 2 ≤ Fintype.card X) (hb : R.b ≤ h) :
    Bound (Fintype.card X) R.lip (noise h) 2 := by
  have hc := (Bound.fixed _ (by norm_num : (0:ℝ) ≤ 4)).raise hn (show 0 ≤ 1 by decide)
  refine (((Bound.level _).add hc).mul (width_bound hb)).change ?_
  unfold Scheme.lip
  rw [Nat.cast_add,Nat.cast_ofNat]
  rfl

lemma amp_bound (hn : 2 ≤ Fintype.card X) (hb : R.b ≤ h) :
    Bound (Fintype.card X) R.amp (amp h) 2 :=
  ((Bound.fixed _ (by norm_num : (0:ℝ) ≤ 1000)).mul
    ((Bound.nat _ hb).pow 2)).mul (lip_bound R hn hb)

lemma U_bound (hn : 2 ≤ Fintype.card X) (hb : R.b ≤ h) (hΔ : R.Δ ≤ h) :
    Bound (Fintype.card X) R.U (jump h) 3 :=
  (((Bound.fixed _ (by norm_num : (0:ℝ) ≤ 10)).mul
    ((Bound.nat _ hb).pow 2)).mul (amp_bound R hn hb)).mul (score_bound R hb hΔ)

lemma L_bound (hn : 2 ≤ Fintype.card X) (hb : R.b ≤ h) (hΔ : R.Δ ≤ h) :
    Bound (Fintype.card X) R.L (spread h) 3 := by
  have h2 := Bound.fixed (Fintype.card X) (by norm_num : (0:ℝ) ≤ 2)
  have h4 := Bound.fixed (Fintype.card X) (by norm_num : (0:ℝ) ≤ 4)
  have he := Bound.nat (Fintype.card X) hb
  have hq := ((h2.mul (center_bound R hΔ)).mul he).add
    ((Bound.fixed _ (by norm_num : (0:ℝ) ≤ 200)).mul (Bound.nat _ hΔ))
  have hs := ((h4.mul (amp_bound R hn hb)).mul (score_bound R hb hΔ)).mul hq
  exact (h4.mul he).mul (hs.add ((h2.mul (lip_bound R hn hb)).raise hn (show 2 ≤ 3 by decide)))

lemma windows_bound (hn : 2 ≤ Fintype.card X) (hb : R.b ≤ h) (hΔ : R.Δ ≤ h) :
    Bound (Fintype.card X) (R.windows:ℝ) (windows h) 3 := by
  have h4 := (Bound.fixed _ (by norm_num : (0:ℝ) ≤ 4)).mul (U_bound R hn hb hΔ)
  have hc := (Bound.fixed _ zero_le_one).raise hn (show 0 ≤ 3 by decide)
  have hu := (L_bound R hn hb hΔ).add h4
  exact (hu.add hc).mono (by positivity) (Nat.ceil_lt_add_one hu.nn).le

lemma slots_bound (hn : 2 ≤ Fintype.card X) (hb : R.b ≤ h) (hΔ : R.Δ ≤ h) :
    Bound (Fintype.card X) ((3*(2*R.windows+1) : ℕ):ℝ) (slots h) 3 := by
  have ht := (Bound.fixed _ (by norm_num : (0:ℝ) ≤ 2)).mul (windows_bound R hn hb hΔ)
  have hc := (Bound.fixed _ zero_le_one).raise hn (show 0 ≤ 3 by decide)
  refine ((Bound.fixed _ (by norm_num : (0:ℝ) ≤ 3)).mul (ht.add hc)).change ?_
  push_cast
  rfl

#print axioms slots_bound
end Polylog
end KiwiLean.R412.Routing
