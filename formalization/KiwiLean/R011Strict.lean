import KiwiLean.R011Charge
import KiwiLean.R011Slice
import KiwiLean.R011Numeric
import KiwiLean.R011Cap
import KiwiLean.R011Lift

namespace KiwiLean.R011
open Finset
variable {α : Type} [DecidableEq α] {s I : Finset α} {A B : Finset (Finset α)}
    {w : α → α → ℝ} {b : α → ℝ} {t : ℕ}

theorem Cross.symm (h : Cross A B t) : Cross B A t :=
  fun d hd a ha => by rw [inter_comm, h _ ha _ hd]

private theorem mixed (ch : Chart s A I w b) (hb : OnGround s B) (h : Cross A B t)
    (mb : Maj s B) : ∀ i ∈ I, ∃ j ∈ s, w j i < 0 := by
  intro i hi
  have pos := mb i (ch.sub hi)
  obtain ⟨d,hd⟩ := card_pos.mp (show 0 < (B.filter (fun a => i ∈ a)).card by omega)
  obtain ⟨hd,di⟩ := mem_filter.mp hd
  by_contra! hn
  have hp : 0 < ∑ j ∈ d, w j i := sum_pos' (fun j hj => hn j (hb _ hd hj))
    ⟨i,di,by rw [ch.pivot i hi i hi,ite_eq_left rfl]; exact one_pos⟩
  exact hp.ne (ch.orthogonal hb h i hi d hd).symm

/-- Count a largest terminal fibre on each side and charge its independent
directions to coordinates. This avoids an entropy estimate on the whole slice. -/
theorem strict_large (ha : OnGround s A) (hb : OnGround s B) (h : Cross A B t)
    (ht : 0 < t) (hn : 2*t ≤ s.card+1) (ma : Maj s A) (mb : Maj s B)
    (aa : 1 < A.card) (bb : 1 < B.card) :
    (A.card : ℚ)*B.card < opt s.card t := by
  obtain ⟨I,J,w,d,v,e,L,R,_,lt⟩ := exists_disjoint_charts s A B t ht
    (card_pos.mp (by omega)) (card_pos.mp (by omega)) ha hb h
  have ua := mixed L hb h mb
  have ub := mixed R ha h.symm ma
  obtain ⟨F,D,p,r,a,hr,ra,roomA,xa⟩ := slice L ha ma ua aa
  obtain ⟨G,E,q,l,b,hl,lb,roomB,yb⟩ := slice R hb mb ub bb
  obtain ⟨top,fa,fb⟩ := charge a b ha hb ma mb h
  let k := s.card - (I.card+J.card)
  have size : s.card = I.card+J.card+k := by unfold k; omega
  have bound := numeric_strict I.card J.card k r l t
    ((A.card : ℚ)/2^I.card) ((B.card : ℚ)/2^J.card)
    (by omega) (by omega) (by omega) ht (by omega) hr hl
    (by omega) (by omega) (by omega) (div_nonneg (Nat.cast_nonneg _) (by positivity)) (div_nonneg (Nat.cast_nonneg _) (by positivity))
    (chart_cap L ha ma (by omega) ua) (chart_cap R hb mb (by omega) ub) xa yb
  rw [div_mul_div_comm,div_lt_iff₀ (by positivity)] at bound
  rw [opt_high hn,size,pow_add,pow_add]
  exact bound.trans_eq (by ring)

private theorem strict_singleton (ha : OnGround s A) (hb : OnGround s B) (h : Cross A B t)
    (ht : 0 < t) (hn : 2*t ≤ s.card+1) (ma : Maj s A) (mb : Maj s B)
    (small : A.card ≤ 1) (high : opt s.card t ≤ (A.card : ℚ)*B.card) :
    s.card+1 = 2*t ∧ (A.card : ℚ)*B.card = opt s.card t ∧
      Saturated s A B ∧ A = {s} ∧ B = s.powersetCard t := by
  have pos : 0 < A.card * B.card := by
    exact_mod_cast (opt_pos (show t ≤ s.card by omega)).trans_le high
  have pa := pos_of_mul_pos_left pos (Nat.zero_le _)
  have pb := pos_of_mul_pos_right pos (Nat.zero_le _)
  obtain ⟨a,ae⟩ := card_eq_one.mp (show A.card = 1 by omega)
  have full : a = s := by
    refine Subset.antisymm (ha a (by simp [ae])) ?_
    intro x hx
    by_contra no
    have := ma x hx
    simp [ae,filter_singleton,no] at this
  subst a
  have size := card_lt_twice_of_majority B s t (card_pos.mp (by omega)) mb
    (fun d hd => (h _ (by simp [ae]) _ hd).le)
  have sub : B ⊆ s.powersetCard t := by
    intro d hd
    refine mem_powersetCard.mpr ⟨hb d hd,?_⟩
    simpa [inter_eq_right.mpr (hb _ hd)] using h s (by simp [ae]) d hd
  have e := opt_low (show s.card+1 ≤ 2*t by omega)
  have level : B = s.powersetCard t := by
    apply eq_of_subset_of_card_le sub
    rw [card_powersetCard]
    simpa [ae,e] using high
  obtain ⟨I,J,w',b',v,d,ch,cj,_,lt⟩ := exists_disjoint_charts s A B t ht
    (card_pos.mp pa) (card_pos.mp pb) ha hb h
  rw [← ch.rank,← cj.rank] at lt
  have lower : s.card ≤ rk s B + 1 := by
    by_cases hlt : t < s.card
    · rw [level]; exact rk_level ht hlt
    omega
  have zero : rk s A = 0 := by omega
  exact ⟨by omega,by simp [ae,level,e],⟨by omega,Or.inl (by rw [zero,ae,card_singleton,pow_zero])⟩,ae,level⟩

theorem strict_case (ha : OnGround s A) (hb : OnGround s B) (h : Cross A B t)
    (ht : 0 < t) (hn : 2*t ≤ s.card+1) (ma : Maj s A) (mb : Maj s B) :
    (A.card : ℚ)*B.card < opt s.card t ∨
      (s.card+1 = 2*t ∧ (A.card : ℚ)*B.card = opt s.card t ∧ Saturated s A B ∧
        ((A = {s} ∧ B = s.powersetCard t) ∨ (B = {s} ∧ A = s.powersetCard t))) := by
  rcases lt_or_ge ((A.card : ℚ)*B.card) (opt s.card t) with lt|ge
  · exact Or.inl lt
  right
  rcases le_or_gt A.card 1 with a|a
  · obtain ⟨n,e,sat,p⟩ := strict_singleton ha hb h ht hn ma mb a ge
    exact ⟨n,e,sat,.inl p⟩
  rcases le_or_gt B.card 1 with b|b
  · obtain ⟨n,e,sat,p⟩ := strict_singleton hb ha h.symm ht hn mb ma b (by rwa [mul_comm])
    exact ⟨n,by rwa [mul_comm],sat.symm,.inr p⟩
  exact False.elim (ge.not_gt (strict_large ha hb h ht hn ma mb a b))

#print axioms strict_case
end KiwiLean.R011
