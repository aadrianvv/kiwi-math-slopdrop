import KiwiLean.R011Lift
import KiwiLean.R011Small
import KiwiLean.R011Free
import KiwiLean.R011Strict

namespace KiwiLean.R011
open Finset
variable {α : Type} [DecidableEq α] {s : Finset α} {A B : Finset (Finset α)} {t : ℕ}

/-- At the threshold the two conclusions about extremal pairs both apply. -/
private def Bound (s : Finset α) (A B : Finset (Finset α)) (t : ℕ) : Prop :=
  (A.card : ℚ)*B.card ≤ opt s.card t ∧
  ((A.card : ℚ)*B.card = opt s.card t → 0 < t →
    (s.card+1 ≤ 2*t → t ≤ s.card →
      ((A = {s} ∧ B = s.powersetCard t) ∨ (B = {s} ∧ A = s.powersetCard t))) ∧
    (2*t ≤ s.card+1 → Saturated s A B))

private theorem Bound.symm (p : Bound s A B t) : Bound s B A t := by
  unfold Bound
  rw [mul_comm (B.card : ℚ)]
  refine ⟨p.1, fun eq ht => ?_⟩
  obtain ⟨low, high⟩ := p.2 eq ht
  exact ⟨fun hn hs => (low hn hs).symm, fun hn => (high hn).symm⟩

/-- Deleting a weak-majority point loses at most a factor of two. At the
threshold this loss is strictly smaller than the growth of the optimum. -/
private theorem weak_step (ha : OnGround s A) (hb : OnGround s B) (h : Cross A B t)
    (ht : 0 < t) (hn : 2*t ≤ s.card+1) (ma : ¬Maj s A)
    (ih : ∀ {u : Finset α} {C D : Finset (Finset α)}, u.card+1 = s.card →
      OnGround u C → OnGround u D → Cross C D t → Bound u C D t) :
    Bound s A B t := by
  unfold Maj at ma
  push Not at ma
  obtain ⟨x, hx, bad⟩ := ma
  have count := card_filter_add_card_filter_not (s := A) (fun a : Finset α => x ∈ a)
  have weak : A.card ≤ 2 * (A.filter (fun a => x ∉ a)).card := by omega
  obtain ⟨C, D, sub, proj, miss, _, cross, lower⟩ := delete_not_majority A B x t h weak
  have hc : OnGround (s.erase x) C := fun a hm y hy =>
    mem_erase.mpr ⟨fun e => miss a hm (e ▸ hy), ha a (sub hm) hy⟩
  have hd : OnGround (s.erase x) D := by
    intro d hm
    obtain ⟨b, bB, rfl⟩ := mem_image.mp (proj hm)
    exact erase_subset_erase x (hb b bB)
  have size := card_erase_add_one hx
  have upper := (ih size hc hd cross).1
  have low : (A.card : ℚ)*B.card ≤ 2*((C.card : ℚ)*D.card) := by exact_mod_cast lower
  have dbl := opt_double (s.erase x).card t
  rw [size] at dbl
  refine ⟨by linarith only [low, upper, dbl], fun eq _ => ⟨?_, ?_⟩⟩
  · intro hn' hs
    have strict := opt_double_strict (n := (s.erase x).card) (t := t) (by omega) (by omega)
    rw [size] at strict
    linarith only [low, upper, strict, eq]
  · intro _
    apply lift_equality hx ha hb h ht hn eq weak
    intro u E F card he hf hcross
    have step := ih card he hf hcross
    exact ⟨step.1, fun e => (step.2 e ht).2⟩

/-- Induct simultaneously on the product bound and the equality conditions
on either side of the threshold. -/
theorem acz_bound (ha : OnGround s A) (hb : OnGround s B) (h : Cross A B t) :
    (A.card : ℚ)*B.card ≤ opt s.card t ∧
    ((A.card : ℚ)*B.card = opt s.card t → 0 < t →
      (s.card+1 ≤ 2*t → t ≤ s.card →
        ((A = {s} ∧ B = s.powersetCard t) ∨ (B = {s} ∧ A = s.powersetCard t))) ∧
      (2*t ≤ s.card+1 → Saturated s A B)) := by
  change Bound s A B t
  induction s using (measure (fun u : Finset α => u.card)).wf.induction generalizing A B t with
  | h s ih =>
    have step {u : Finset α} {C D : Finset (Finset α)} {k : ℕ}
        (size : u.card+1 = s.card) (hc : OnGround u C) (hd : OnGround u D)
        (cross : Cross C D k) : Bound u C D k :=
      ih u (show u.card < s.card by omega) hc hd cross
    by_cases ht : t = 0
    · subst t
      exact ⟨(zero_equality ha hb h).1, fun _ pos => (Nat.lt_irrefl _ pos).elim⟩
    replace ht := Nat.pos_of_ne_zero ht
    by_cases hn : s.card+1 < 2*t
    · obtain ⟨le, rigid⟩ := small_bound ha hb h hn (by
        intro u C D size hc hd cross
        have low : u.card+1 ≤ 2*(t-1) := by omega
        have prev := step size hc hd cross
        unfold Bound at prev
        rw [opt_low low] at prev
        refine ⟨by exact_mod_cast prev.1, fun eq' hs => ?_⟩
        exact (prev.2 (by exact_mod_cast eq') (by omega)).1 low hs)
      unfold Bound
      rw [opt_low hn.le]
      refine ⟨by exact_mod_cast le, fun eq' _ => ⟨?_, fun he => (hn.not_ge he).elim⟩⟩
      exact fun _ => rigid (by exact_mod_cast eq')
    replace hn := le_of_not_gt hn
    by_cases ma : Maj s A
    · by_cases mb : Maj s B
      · rcases strict_case ha hb h ht hn ma mb with lt | ⟨_, eq, sat, orient⟩
        · exact ⟨lt.le, fun eq => (lt.ne eq).elim⟩
        · exact ⟨eq.le, fun _ _ => ⟨fun _ _ => orient, fun _ => sat⟩⟩
      · exact (weak_step hb ha h.symm ht hn mb step).symm
    · exact weak_step ha hb h ht hn ma step

#print axioms acz_bound

end KiwiLean.R011
