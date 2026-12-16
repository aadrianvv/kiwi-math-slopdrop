import KiwiLean.R412.DyadicTape
import KiwiLean.R412.RationalRanges

/-!
# R412: the exact rational perturbation on the common grid

The slot test uses the *base* channel of the local edge, so two
different charts use identical random words on a shared edge.
An empty forbidden or complementary set needs no special convention
other than taking the exact cap.
-/

set_option autoImplicit false
open Finset
namespace KiwiLean.R412.Perturbation.Exact
open Bump.Exact Shifts.Exact

variable {X G : Type*} {E : Type} {l M m : ℕ} [Fintype X] [DecidableEq X]
    {d : X → X → ℚ} {D : PseudoMetricSpace X}

theorem height_eq (hd : Scores d D) (A Y : Finset X) (p : ℚ) (x : X) :
    (wallQ d ((univ \ A) ∪ Y) p x:ℝ) = height D A Y p x := by
  let F := (univ \ A) ∪ Y
  have hh (z) : z ∈ F ↔ z ∉ A ∨ z ∈ Y := by simp [F]
  rw [wallQ]
  split
  · next hn =>
    rw [Rat.cast_min,inf_cast hn (hd x)]
    exact le_antisymm (le_height D (min_le_left ..) (fun z hz =>
      (min_le_right ..).trans (inf'_le (pdist D x) ((hh _).mpr hz))))
      (le_min (height_le ..) (le_inf' _ _ (fun z hz => height_le_dist D ((hh z).mp hz))))
  · next hn =>
    exact le_antisymm (le_height D le_rfl (fun z hz => (hn ⟨z,(hh z).mpr hz⟩).elim))
      (height_le ..)

structure Channels (X G E : Type*) where
  base : E → G
  forbidden : E → Finset X
  initial : X → E → ℚ
  sign : E → ℚ

namespace Channels

variable [DecidableEq G] (Z : Channels X G E) (d : X → X → ℚ) (c : Paint X l M)

def multiplier (x : X) (e : E) (s : Slots X G l M) : ℚ :=
  if s.1 = Z.base e then
    let A := univ.filter (fun z => c s.2.1 s.2.2.1 z = s.2.2.2)
    wallQ d ((univ \ A) ∪ Z.forbidden e) (resolution s.2.1 / (8*M)) x
  else 0

def noise [Fintype G] (x : X) (σ : Slots X G l M → Fin m) (e : E) :=
  ∑ s, ((σ s).val:ℚ)/m * Z.multiplier d c x e s

def scores [Fintype G] (x : X) (σ : Slots X G l M → Fin m) (e : E) :=
  Z.initial x e + Z.sign e * Z.noise d c x σ e

structure Models (R : Reader X G E) : Prop where
  base : Z.base = R.base
  forbidden : Z.forbidden = R.forbidden
  initial : ∀ x e, (Z.initial x e:ℝ) = R.initial x e
  sign : ∀ e, (Z.sign e:ℝ) = R.sign e

variable {Z d c} {R : Reader X G E} (W : Series D l M)
    (H : Z.Models R) (hd : Scores d D)

include H hd

theorem Models.multiplier_eq (x : X) (e : E) (s : Slots X G l M) :
    (Z.multiplier d W.color x e s:ℝ) = (W.array R).multiplier x e s := by
  simp only [multiplier,Cells.multiplier,Series.array,R.once,H.base,H.forbidden]
  split
  · rw [height_eq hd]
    simp [resolution,dyadic]
    congr 1
    ext z
    simp
  exact Rat.cast_zero

theorem Models.scores_eq [Fintype G] (x : X) (σ : Slots X G l M → Fin m) (e : E) :
    (Z.scores d W.color x σ e:ℝ) = (W.array R).scores x σ e := by
  simp only [scores,Cells.scores,Rat.cast_add,Rat.cast_mul,H.initial,H.sign,noise,
    Cells.noise,Rat.cast_sum,Rat.cast_div,Rat.cast_natCast,draw,
    Models.multiplier_eq W H hd]
  rfl

#print axioms height_eq
#print axioms Models.scores_eq
end Channels
end KiwiLean.R412.Perturbation.Exact
