import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic

/-! # Ordered lifts of three pinned angles at an arbitrary gap -/
namespace KiwiLean.R404.RingTransfer
open Set
theorem angular_order {a b : Fin 3 → ℝ} {T g r : ℝ} (rp : 0 < r)
    (fine : 8*r < g) (first : g ≤ b 0) (one : g ≤ b 1-b 0)
    (two : g ≤ b 2-b 1) (last : g ≤ T-b 2)
    (range : ∀ k, a k ∈ Ioc 0 T)
    (nowrap : ∀ k, |a k-b k| ≤ T-8*r → |a k-b k| ≤ 2*r) :
    (∀ k, a k ∈ Ioo 0 T) ∧ a 0<a 1 ∧ a 1<a 2 ∧ ‖a-b‖ ≤ 2*r := by
  have room (k : Fin 3) : g ≤ b k ∧ g ≤ T-b k := by
    have r0 : g ≤ b 0 ∧ g ≤ T-b 0 := ⟨first,by linarith only [one,two,last,rp,fine]⟩
    have r1 : g ≤ b 1 ∧ g ≤ T-b 1 := ⟨by linarith only [first,one,rp,fine],by linarith only [two,last,rp,fine]⟩
    have r2 : g ≤ b 2 ∧ g ≤ T-b 2 := ⟨by linarith only [first,one,two,rp,fine],last⟩
    fin_cases k
    · exact r0
    · exact r1
    · exact r2
  have close (k : Fin 3) : |a k-b k| ≤ 2*r := by
    apply nowrap
    rw [abs_le]
    constructor <;> linarith only [(range k).1,(range k).2,(room k).1,(room k).2,rp,fine]
  refine ⟨?_,?_,?_,?_⟩
  · intro k
    exact ⟨(range k).1,by linarith only [(abs_le.mp (close k)).2,(room k).2,fine,rp]⟩
  · linarith only [(abs_le.mp (close 0)).2,(abs_le.mp (close 1)).1,one,fine,rp]
  · linarith only [(abs_le.mp (close 1)).2,(abs_le.mp (close 2)).1,two,fine,rp]
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2*r)).mpr
  intro k
  simpa only [Pi.sub_apply,Real.norm_eq_abs] using close k

#print axioms angular_order
end KiwiLean.R404.RingTransfer
