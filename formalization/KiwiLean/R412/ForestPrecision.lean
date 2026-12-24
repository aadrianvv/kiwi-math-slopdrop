import KiwiLean.R412.ForestSheet

/-!
# R412: the input width of a finite forest instance

This number bounds the mass denominator, the largest level, the
number of occupied labels, the load budget and the lengths of
all permitted coupling rows. No external coefficient bound is
supplied.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Scheme
open Adaptive

variable {X J I B L E : Type*} (R : Scheme X J I B L E) [Fintype X] [Fintype J] [Fintype I]

def enc := Nat.clog 2 (R.budget+(R.b+1)+
  ScaleTable.base (Fintype.card X) R.b*(Fintype.card X)^2+
  Fintype.card I+Fintype.card (J×I×X))

variable [Nonempty I] [Fintype L] [DecidableEq L]

theorem precision (hn : 0 < Fintype.card X) :
    R.sheet.labels.labels.card ≤ 2^R.enc ∧ R.sheet.den ≤ 2^R.enc ∧
    Short R.enc R.sheet.K ∧ (∀ j ≤ R.N, Short R.enc (R.sheet.scale j)) ∧
    (R.b:ℝ)+1 ≤ (2:ℝ)^R.enc := by
  have h : R.budget+(R.b+1)+ScaleTable.base (Fintype.card X) R.b*(Fintype.card X)^2+
        Fintype.card I+Fintype.card (J×I×X) ≤ 2^R.enc :=
    Nat.le_pow_clog (by decide) _
  refine ⟨(card_le_univ _).trans ?_,?_,?_,?_,?_⟩
  · omega
  · change Fintype.card I ≤ _
    omega
  · exact Short.nat (show R.budget ≤ 2^R.enc by omega)
  · exact fun j _ => ScaleTable.bits R.b hn (by omega) j
  · exact_mod_cast (show R.b+1 ≤ 2^R.enc by omega)

variable [Fintype E] {R}

theorem Checks.bits (H : R.Checks) (x : X) :
    (R.sheet.matrix R.sheet.indices).bits (Tests.blockBits R.enc) := by
  obtain ⟨ha,hl,hk,hs,hb⟩ := R.precision (Fintype.card_pos_iff.mpr ⟨x⟩)
  exact R.sheet.short _ ha hl hk hs ((H.schedule x).charts.local_size hb)

end KiwiLean.R412.Routing.Scheme
