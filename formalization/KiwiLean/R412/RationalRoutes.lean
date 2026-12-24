import KiwiLean.R412.RationalRanges
import KiwiLean.R412.ChartLayer

/-!
# R412: the exact finite minima and the actual suppression predicates

The board holds the geometric data which are fixed before optimization.
For a rational chart table the two operations are a minimum over the
listed routes and an existential test with a rational bound. The latter
uses unnormalized distances; the former uses the dyed directions.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset

namespace KiwiLean.R412.Bump.Exact
open Threshold Shifts.Exact
open Bump.Parameters

structure Board (X L E : Type*) where
  routes : X → X → Finset (Route L)
  parts : X → X → Route L → Parts X E
  trigger : X → X → Route L → Bool

namespace Board

variable {X L E : Type*} (Z : Board X L E)

def price (P : Parts X E) (d : E → X → X → ℚ) : ℚ :=
  ∑ j, d (P.edge j) (P.src j) (P.dst j)

def profile (d : E → X → X → ℚ) (b : ℚ) (x y : X) :=
  if h : (Z.routes x y).Nonempty then
    (Z.routes x y).inf' h (fun p => price (Z.parts x y p) d / b) else 0

def mask [Fintype X] (d : E → X → X → ℚ) (lam : ℚ) :=
  univ.filter fun x => ∃ y, ∃ p ∈ Z.routes x y,
    price (Z.parts x y p) d ≤ lam ∧ Z.trigger x y p = true

theorem price_eq (P : Parts X E) {d : E → X → X → ℚ} {D : E → PseudoMetricSpace X}
    (hd : ∀ e, Scores (d e) (D e)) :
    (price P d:ℝ) = P.cost D := by
  simp only [price,Parts.cost,Rat.cast_sum,hd _ _ _]

variable {B I : Type*} [Fintype L] [DecidableEq L]
  {n : E → ℕ} {a b K s : ℝ} {M : ℕ} {A : Atlas X B L}
  {aux : X → Prop} {S : E → Finset X} {W : Family I X} {g : X → X → ℝ}
  (V : ChartLayer A n a b K aux S W s M g)

structure Models : Prop where
  routes : Z.routes = A.choices
  parts : Z.parts = V.table.parts
  trigger : ∀ x y p, Z.trigger x y p = true ↔ aux y ∨
    ∃ k, (V.table.parts x y p).remote V.chain k

variable {Z V} (H : Z.Models V)

include H

theorem Models.mask_eq [Fintype X] {d : E → X → X → ℚ}
    (hd : ∀ e, Scores (d e) (V.chain e).metric) (lam : ℚ) :
    Z.mask d lam = V.table.mask lam := by
  have he (P : Parts X E) : price P d ≤ lam ↔
      P.cost (fun e => (V.chain e).metric) ≤ (lam:ℝ) := by
    rw [← price_eq P hd]
    exact_mod_cast Iff.rfl
  ext x
  simp only [mask,ChartTable.mask,mem_filter,ChartTable.suppressed,Parts.blocked,
    H.routes,H.parts,H.trigger,he]

theorem Models.profile_eq {π : PseudoMetricSpace X} {d : E → X → X → ℚ}
    {b' : ℚ} (hb : (b':ℝ) = b) (hπ : V.Controls π) (hd : ∀ e, Scores (d e)
      ((V.chain e).eta (W.onSupport (S e)) V.hs.le V.hl (zero_lt_one.trans_le V.hb) K)) :
    Scores (Z.profile d b') π := by
  intro x y
  obtain ⟨p,hp,hx⟩ := hπ.attains x y
  have he (q : Route L) (hq : q ∈ A.choices x y) :
      ((price (Z.parts x y q) d/b':ℚ):ℝ) = V.normalized.chart.cost x y q := by
    rw [Rat.cast_div,hb,H.parts,price_eq _ hd,V.norm_cost _ _ _ hq]
  have hn : (A.choices x y).Nonempty := ⟨p,hp⟩
  rw [profile,H.routes,dite_eq_left hn]
  apply le_antisymm
  · rw [hx,← he _ hp]
    exact_mod_cast (inf'_le (fun q => price (Z.parts x y q) d / b') hp)
  obtain ⟨q,hq,hu⟩ := (A.choices x y).exists_mem_eq_inf' hn
    (fun q => price (Z.parts x y q) d / b')
  rw [hu,he _ hq]
  classical
  exact hπ.minimal x y q (mem_filter.mp hq).2

end Board
end KiwiLean.R412.Bump.Exact
