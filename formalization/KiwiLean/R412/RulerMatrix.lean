import KiwiLean.R412.ScalarMatrix
import KiwiLean.R412.SwingMatrix
import KiwiLean.R412.BlockBits

/-!
# R412: the complete directional matrix on one edge and level

The three kinds of columns are directional distances, signed
scalar values, and oscillation payments. The rows have the same
linear bit bound as the base block. From any passing vector
extract the actual chain with both sign and payment properties.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Adaptive
open Threshold

abbrev RulerIndex (X I : Type*) (n : ℕ) :=
  (X × X) ⊕ Fin (n+1) × (X ⊕ I)

abbrev RulerRows (X I : Type*) (n : ℕ) :=
  Tests.OrderIndex X ⊕ (Fin (n+1) × (Tests.ScalarIndex X ⊕ Tests.GaugeRows I X))

variable {X I : Type*} {m n b L : ℕ} {D : ℝ} {M : Family I X}

namespace Ruler

variable (R : Ruler X n D) (J : RulerIndex X I n → Fin m)

def dis (J : RulerIndex X I n → Fin m) (x y : X) := J (.inl (x,y))
def val (J : RulerIndex X I n → Fin m) (j : Fin (n+1)) (x : X) := J (.inr (j,.inl x))
def osc (J : RulerIndex X I n → Fin m) (j : Fin (n+1)) (i : I) := J (.inr (j,.inr i))

open Tests in
def equations (M : Family I X) (L : ℕ) (s K : ℚ) : Tests (RulerRows X I n) m :=
  merge (orderMatrix R (dis J) s) (each (fun j =>
    merge (scalarMatrix R (dis J) (R.site j) (val J j) s)
      (swingMatrix M (val J j) (osc J j) L K)))

def distAt (J : RulerIndex X I n → Fin m) (w : Fin m → ℝ) (x y : X) := w (dis J x y)
def scalarAt (J : RulerIndex X I n → Fin m) (w : Fin m → ℝ) (j : Fin (n+1)) (x : X) :=
  w (val J j x)

open Tests in
theorem holds_equations (hu : Uniform M L) (s K : ℚ) (w : Fin m → ℝ) :
    (R.equations J M L s K).Holds w ↔
      R.Legal M (distAt J w) (scalarAt J w) s K ∧
        ∀ j, Swing M (scalarAt J w j) (fun i => w (osc J j i)) K := by
  rw [equations,holds_merge,holds_orderMatrix,holds_each]
  constructor
  · rintro ⟨hd,h⟩
    have hg (j : Fin (n+1)) := (holds_merge _ _ _).mp (h j)
    have hw (j : Fin (n+1)) := (holds_swingMatrix hu _ _ _ _).mp (hg j).2
    exact ⟨⟨hd,fun j => (holds_scalarMatrix R _ _ _ _ _ hd.metric.sym).mp (hg j).1,
      fun j => (hw j).pay⟩,hw⟩
  · rintro ⟨h,hw⟩
    exact ⟨h.dist,fun j => (holds_merge _ _ _).mpr
      ⟨(holds_scalarMatrix R _ _ _ _ _ h.dist.metric.sym).mpr (h.scalar j),
       (holds_swingMatrix hu _ _ _ _).mpr (hw j)⟩⟩

open Tests in
theorem short_equations {s K : ℚ} (ha : M.labels.card ≤ 2^b)
    (hl : L ≤ 2^b) (hs : Short b s) (hk : Short b K) :
    (R.equations J M L s K).ShortRows (blockBits b) := by
  have hb : 4 ≤ 2^blockBits b := le_trans (show 4 ≤ (2:ℕ)^2 by decide)
    (pow_le_pow_right₀ (by norm_num) (by unfold blockBits; omega))
  have hi : b ≤ blockBits b := by unfold blockBits; omega
  have h2 : Short 1 2 := by simpa using Short.nat (b := 1) (n := 2) (by decide)
  have hq : Short (blockBits b) ((L:ℚ)*(2*K)) :=
    ((Short.nat hl).times (h2.times hk)).mono (by unfold blockBits; omega)
  rw [equations]
  apply ShortRows.merge (short_orderMatrix _ _ (hs.mono hi) hb)
  apply short_each
  exact fun _ => (short_scalarMatrix _ _ _ _ (hs.mono hi) hb).merge
    (short_swingMatrix _ _ (ha.trans (pow_le_pow_right₀ (by norm_num) hi)) hb hq)

end Ruler
end KiwiLean.R412.Adaptive
