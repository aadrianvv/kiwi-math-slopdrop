import KiwiLean.R011Forms
import KiwiLean.R011Peak

namespace KiwiLean.R011
open Finset
variable {α : Type} [DecidableEq α]

/-- At most half the subsets of a set of size at least two lie in one
level. Equality in Pascal's recurrence would require two adjacent levels
to be the unique largest one. -/
private theorem half_level {m : ℕ} (hm : 2 ≤ m) (j : ℕ) :
    2*m.choose j ≤ 2^m ∧ (2*m.choose j = 2^m → j = 1) := by
  induction m, hm using Nat.le_induction generalizing j with
  | base =>
    by_cases hj : j ≤ 2
    · interval_cases j <;> decide
    rw [Nat.choose_eq_zero_of_lt (by omega : 2 < j)]
    omega
  | succ m hm ih =>
    have lt : 2*(m+1).choose j < 2^(m+1) := by
      rw [pow_succ]
      cases j with
      | zero =>
        rw [Nat.choose_zero_right]
        have := Nat.pow_le_pow_right (by decide : 0 < 2) hm
        omega
      | succ j =>
        rw [Nat.choose_succ_succ]
        obtain ⟨le₁,eq₁⟩ := ih j
        obtain ⟨le₂,eq₂⟩ := ih j.succ
        omega
    exact ⟨lt.le,fun e => (lt.ne e).elim⟩

private theorem scale_opt (n m t : ℕ) : 2^m * opt n t ≤ opt (n+m) t := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ',mul_assoc,← Nat.add_assoc]
    exact (mul_le_mul_of_nonneg_left ih (by norm_num)).trans (opt_double _ _)

variable {s X : Finset α} {A B : Finset (Finset α)} {t : ℕ}

/-- A member of A containing X fixes the level of each fibre of the
projection of B onto the complement of X. -/
private theorem fibre_level (a : Finset α) (ha : a ∈ A) (xa : X ⊆ a)
    (h : Cross A B t) (b : Finset α) (hb : b ∈ B) :
    (b ∩ X).card = t - (a ∩ (b \ X)).card := by
  have eq := card_sdiff_add_card_inter (a ∩ b) X
  have hx : b ∩ X ⊆ a := inter_subset_right.trans xa
  rw [inter_sdiff_assoc,inter_assoc,inter_eq_right.mpr hx,h a ha b hb] at eq
  omega

/-- The level bound, summed over all fibres, with the equality condition. -/
private theorem projection_bound (h : Cross A B t) (wide : 2 ≤ X.card)
    (act : ∃ a ∈ A, X ⊆ a) :
    2*B.card ≤ 2^X.card * (B.image (· \ X)).card ∧
    (2*B.card = 2^X.card * (B.image (· \ X)).card → ∀ b ∈ B, (b ∩ X).card = 1) := by
  obtain ⟨a,ha,xa⟩ := act
  let D := B.image (· \ X)
  let F (d : Finset α) := B.filter (fun b => b \ X = d)
  let level (d : Finset α) := t - (a ∩ d).card
  have size (d : Finset α) : (F d).card ≤ X.card.choose (level d) := by
    rw [← card_powersetCard]
    apply card_le_card_of_injOn (fun b => b ∩ X)
    · intro b hb
      obtain ⟨bb,bd⟩ := mem_filter.mp hb
      exact mem_powersetCard.mpr ⟨inter_subset_right,by
        rw [fibre_level a ha xa h b bb,bd]⟩
    · intro b hb c hc eq
      have be := (mem_filter.mp hb).2
      have ce := (mem_filter.mp hc).2
      change b ∩ X = c ∩ X at eq
      exact (sdiff_union_inter b X).symm.trans
        ((congrArg₂ (· ∪ ·) (be.trans ce.symm) eq).trans (sdiff_union_inter c X))
  have cap (d : Finset α) (_ : d ∈ D) : 2*(F d).card ≤ 2^X.card :=
    (Nat.mul_le_mul_left 2 (size d)).trans (half_level wide (level d)).1
  have count : B.card = ∑ d ∈ D, (F d).card :=
    card_eq_sum_card_fiberwise (f := (· \ X)) (fun b hb => mem_image_of_mem _ hb)
  have left : 2*B.card = ∑ d ∈ D, 2*(F d).card := by rw [count,mul_sum]
  have right : 2^X.card * D.card = ∑ _d ∈ D, 2^X.card := by
    rw [sum_const,smul_eq_mul,Nat.mul_comm]
  change 2*B.card ≤ 2^X.card * D.card ∧ (2*B.card = 2^X.card * D.card → _)
  rw [left,right]
  refine ⟨sum_le_sum cap,?_⟩
  intro eq b hb
  have full := (sum_eq_sum_iff_of_le cap).mp eq (b \ X) (mem_image_of_mem _ hb)
  rw [fibre_level a ha xa h b hb]
  apply (half_level wide (level (b \ X))).2
  exact le_antisymm (half_level wide _).1 (full.ge.trans (Nat.mul_le_mul_left 2 (size _)))

/-- In an optimal pair a set of at least two coordinates that is present
together in some member and absent together in at least half the members
is met exactly once by every member of the other family. -/
theorem twin (ha : OnGround s A) (hb : OnGround s B) (h : Cross A B t)
    (hn : 2*t ≤ s.card+1) (eq : (A.card : ℚ)*B.card = opt s.card t)
    (upper : ∀ {u : Finset α} {C D : Finset (Finset α)} {r : ℕ},
      OnGround u C → OnGround u D → Cross C D r → (C.card : ℚ)*D.card ≤ opt u.card r)
    (xs : X ⊆ s) (wide : 2 ≤ X.card) (act : ∃ a ∈ A, X ⊆ a)
    (avoid : ∃ C ⊆ A, A.card ≤ 2*C.card ∧ ∀ a ∈ C, Disjoint a X) :
    ∀ b ∈ B, (b ∩ X).card = 1 := by
  obtain ⟨C,ca,cc,dis⟩ := avoid
  let D := B.image (· \ X)
  have cg : OnGround (s \ X) C := fun a ac => subset_sdiff.mpr ⟨ha a (ca ac),dis a ac⟩
  have dg : OnGround (s \ X) D := by
    intro d hd
    obtain ⟨b,bb,rfl⟩ := mem_image.mp hd
    exact sdiff_subset_sdiff (hb b bb) Subset.rfl
  have cr : Cross C D t := by
    intro a ac d hd
    obtain ⟨b,bb,rfl⟩ := mem_image.mp hd
    rw [← inter_sdiff_assoc,sdiff_eq_self_of_disjoint
      (disjoint_of_subset_left inter_subset_left (dis a ac)),h a (ca ac) b bb]
  have bound := upper cg dg cr
  have scale := scale_opt (s \ X).card X.card t
  rw [show (s \ X).card + X.card = s.card by
    rw [card_sdiff_of_subset xs,Nat.sub_add_cancel (card_le_card xs)]] at scale
  have ac : (A.card : ℚ) ≤ 2*C.card := by exact_mod_cast cc
  have ap : 0 < (A.card : ℚ) :=
    pos_of_mul_pos_left (eq.symm ▸ opt_pos (by omega : t ≤ s.card)) (by positivity)
  obtain ⟨le,finish⟩ := projection_bound h wide act
  apply finish
  refine le_antisymm le ?_
  have rev : (2:ℚ)^X.card * D.card ≤ 2*B.card := by
    apply le_of_mul_le_mul_left _ ap
    calc
      _ ≤ (2*C.card) * (2^X.card * D.card : ℚ) :=
        mul_le_mul_of_nonneg_right ac (by positivity)
      _ = 2 * (2^X.card * ((C.card : ℚ)*D.card)) := by ring
      _ ≤ 2 * opt s.card t := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left bound (by positivity)).trans scale) (by norm_num)
      _ = _ := by rw [← eq]; ring
  exact_mod_cast rev

#print axioms twin

end KiwiLean.R011
