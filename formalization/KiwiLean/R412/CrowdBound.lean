import KiwiLean.R412.CenterBoost
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sigma

/-!
# R412: the sparse-ball count by boosting many centers

A crowded draw gives at least 32^r promotions, where 64r ≤ M.
Record the boosted draw and 16^r possible residue strings. The promoted
subset is recovered from the boosted ranking alone. This yields a 2^-r
bound directly on the finite sample space, without conditioning on a
random threshold.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Shifts

variable {X : Type*} {M r : ℕ}

private def number (A : Finset X) (h : A.card = r) : A ≃ Fin r :=
  Fintype.equivFinOfCardEq ((Fintype.card_coe A).trans h)

private def pack (r : ℕ) (u : Trial X M) (A : Finset X) (i : Fin r) : Fin 16 :=
  if h : A.card = r then residue (u ((number A h).symm i).val) else 0

private theorem pack_eq {A : Finset X} (ha : A.card = r) {u v : Trial X M}
    (h : pack r u A = pack r v A) (x : X) (hx : x ∈ A) :
    residue (u x) = residue (v x) := by
  have hh := congrFun h (number A ha ⟨x,hx⟩)
  simpa [pack,ha] using hh

theorem many_choices (hr : 64*r ≤ M) : 32^r ≤ M.choose r := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos r)
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  calc
    _ ≤ r^r * 32^r := Nat.mul_le_mul_right _ (Nat.factorial_le_pow r)
    _ = (r*32)^r := (mul_pow _ _ _).symm
    _ ≤ (M+1-r)^r := Nat.pow_le_pow_left (by omega) _
    _ ≤ M.descFactorial r := Nat.pow_sub_le_descFactorial _ _

variable [Fintype X] (D : PseudoMetricSpace X) {p : ℝ}

def crowd (D : PseudoMetricSpace X) (p : ℝ) (x : X) (M : ℕ) : Finset (Trial X M) :=
  univ.filter fun u => valid u ∧ M ≤ (near D p u x).card

private def offers (D : PseudoMetricSpace X) (p : ℝ) (x : X) (M r : ℕ) :=
  (crowd D p x M).sigma (fun u => (near D p u x).powersetCard r)

private theorem offers_le (hp : 0 < p) (x : X) (M r : ℕ) :
    (offers D p x M r).card ≤ Fintype.card (Trial X M) * 16^r := by
  let code := fun c : (Σ _ : Trial X M, Finset X) => (boost c.1 c.2,pack r c.1 c.2)
  have hc : Set.InjOn code (offers D p x M r) := by
    rintro ⟨u,A⟩ hu ⟨v,B⟩ hv hh
    obtain ⟨hu,ha⟩ := mem_sigma.mp hu
    obtain ⟨hv,hb⟩ := mem_sigma.mp hv
    obtain ⟨hau,hA⟩ := mem_powersetCard.mp ha
    obtain ⟨hbv,hB⟩ := mem_powersetCard.mp hb
    have hu' := (mem_filter.mp hu).2.1
    have hv' := (mem_filter.mp hv).2.1
    have hh₁ : boost u A = boost v B := congrArg Prod.fst hh
    have hh₂ : pack r u A = pack r v B := congrArg Prod.snd hh
    have htop : topSet (score D p (boost u A) x) A := boost_top D hp hu' hau
    rw [hh₁] at htop
    have he : A = B := top_unique htop (boost_top D hp hv' hbv) (hA.trans hB.symm)
    subst B
    have he' : u = v := recover hh₁ (pack_eq hA hh₂)
    rw [he']
  have hb := card_le_card_of_injOn (t := univ) code (fun _ _ => mem_univ _) hc
  rw [card_univ,Fintype.card_prod,Fintype.card_fun (α := Fin r),Fintype.card_fin,
    Fintype.card_fin] at hb
  exact hb

theorem crowd_bound (hp : 0 < p) (x : X) (hr : 64*r ≤ M) :
    (crowd D p x M).card * 2^r ≤ Fintype.card (Trial X M) := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (16:ℕ)^r by positivity)
  rw [mul_assoc,← mul_pow]
  refine le_trans ?_ (offers_le D hp x M r)
  rw [offers,card_sigma]
  calc
    _ = ∑ _u ∈ crowd D p x M, 32^r := by simp
    _ ≤ _ := by
      refine sum_le_sum ?_
      intro u hu
      rw [card_powersetCard]
      exact (many_choices hr).trans (Nat.choose_le_choose _ (mem_filter.mp hu).2.2)

end KiwiLean.R412.Shifts
