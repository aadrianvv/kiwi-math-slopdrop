import KiwiLean.R552.SmallActivity
import KiwiLean.R552.BadThreshold
import Mathlib.Algebra.Order.Floor.Ring

/-!
# A uniform finite high-activity obstruction

There is one absolute threshold C. At any scale P above C and the
activity parameter U, a regular graph in minimum-edit coordinates
with P⁻² ≤ R/d ≤ d/P⁴⁰ and d ≥ P⁴⁰ has D(z) > P⁻⁴⁰
whenever z ≥ 2d/U. No profile, local regularity, or spectral
hypothesis on the matching polynomial is supplied.
-/

set_option autoImplicit false
noncomputable section
open Finset
namespace KiwiLean.R552.High
open Rounding

variable {q d : ℕ} {G : SimpleGraph (Vert q d)} [DecidableRel G.Adj]
    {U z P C : ℝ}

lemma choose_bad (hd : 0 < d) (ha : 0 < edits G)
    (hc : ∀ (f : Vert q d → ℝ) {a : ℝ},
      0 < a → (∀ v, 0 ≤ f v) → (∑ v, f v) ≤ 2*a →
        ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/1000000 ∧ ε * (heavy f ε).card ≤ (1/10000)*a ∧
          ((heavy f ε).card : ℝ) ≤ C*a) :
    ∃ B : Finset (Vert q d), ∃ ε : ℝ, 0 ≤ ε ∧ 1000000*ε ≤ 1 ∧
      10000*ε*B.card ≤ edits G ∧ (B.card:ℝ) ≤ C*edits G ∧
        ∀ a ∉ B, load G a ≤ ε*d := by
  let f (v : Vert q d) := (d:ℝ)⁻¹ * load G v
  have hh : (∑ v, f v) ≤ 2 * edits G := by
    unfold f
    rw [← mul_sum,load_sum,edits]
    exact le_of_eq (by ring)
  obtain ⟨ε,he,he',hb,hh'⟩ :=
    hc f ha (fun v => mul_nonneg (by positivity) (load_nonneg G v)) hh
  refine ⟨heavy f ε,ε,he.le,by linarith only [he'],by linarith only [hb],hh',?_⟩
  intro a ha'
  have hu : f a ≤ ε := le_of_not_gt fun h => ha' (mem_filter.mpr ⟨mem_univ _,h⟩)
  rw [show f a = load G a / d from (div_eq_inv_mul _ _).symm] at hu
  exact (div_le_iff₀ (by positivity)).mp hu

lemma cap_exists (hp : 100000000 ≤ P) : ∃ K : ℕ, P^3 ≤ (K:ℝ) ∧ (K:ℝ)+5 ≤ 2*P^3 := by
  have hp₀ : 0 < P := by linarith
  refine ⟨⌈P^3⌉₊,Nat.le_ceil _,?_⟩
  have ht := Nat.ceil_lt_add_one (pow_nonneg hp₀.le 3)
  have he := pow_le_pow_left₀ (show (0:ℝ) ≤ 2 by norm_num) (show 2 ≤ P by linarith) 3
  linarith only [he,ht]

theorem high_activity_obstruction :
    ∃ C : ℝ, 100000000 ≤ C ∧ ∀ {q d : ℕ} (H : SimpleGraph (Vert q d))
      [DecidableRel H.Adj], H.IsRegularOfDegree d → minimizes H (Equiv.refl _) →
      ∀ {P U z : ℝ}, C ≤ P → 1 ≤ U → U ≤ P → 2*(d:ℝ)/U ≤ z →
        P^40 ≤ d → P^40 * edits H ≤ d → 1 ≤ P^2 * edits H →
        1 < logDiscrepancy H q d z * P^40 := by
  obtain ⟨C,_,hc⟩ := exists_bad_constant (show (0:ℝ) < 1/1000000 by norm_num)
    (show (0:ℝ) < 1/10000 by norm_num)
  refine ⟨max 100000000 C,le_max_left _ _,?_⟩
  intro q d G _ hr hm P U z hp hU hu hz hd hs hl
  have hp' := (le_max_left _ _).trans hp
  have hp₀ : 0 < P := by linarith only [hp']
  have hp₁ : 1 ≤ P := by linarith only [hp']
  have hdeg : 2 ≤ d := by
    have hh := pow_le_pow_right₀ hp₁ (show 1 ≤ 40 by decide)
    rw [pow_one] at hh
    exact_mod_cast (show (2:ℝ) ≤ d by linarith only [hh,hd,hp'])
  have ha : 0 < edits G := pos_of_mul_pos_right (zero_lt_one.trans_le hl) (sq_nonneg _)
  obtain ⟨B,ε,he,he',hb,hb',hg⟩ := choose_bad (by omega) ha (fun f => hc f)
  obtain ⟨K,hk,hk'⟩ := cap_exists hp'
  by_contra! hsmall
  obtain ⟨x,I,hx,hx₁,hx₂,hi,hi',hm',hi₀,hgap⟩ :=
    select_small_activity hdeg hr hp' hU hu hz hk' hsmall
  have s : Scale d (edits G) P x K B.card I := ⟨by positivity,ha,hp',hd,hs,hl,
    hx,hx₁,hx₂,hk,hk',Nat.cast_nonneg _,hb'.trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hp) ha.le),hi,hi'⟩
  have hD : logDiscrepancy G q d x ≤ edits G := by
    refine hm'.trans (le_of_mul_le_mul_right ?_ (pow_pos hp₀ 40))
    exact hsmall.trans (hl.trans ((mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hp₁ (show 2 ≤ 40 by decide)) ha.le).trans_eq (mul_comm _ _)))
  exact switch_conflict hr hm s he he' hb hg hD hi₀ hgap

#print axioms high_activity_obstruction
end KiwiLean.R552.High
