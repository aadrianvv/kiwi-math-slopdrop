import KiwiLean.R011Rank
import KiwiLean.R011Peak

namespace KiwiLean.R011
open Finset

variable {α : Type} [DecidableEq α]

/-- The two ranks exhaust the available dimension, with one family
realizing all binary patterns on its independent coordinates. -/
def Saturated (s : Finset α) (A B : Finset (Finset α)) :=
  rk s A + rk s B + 1 = s.card ∧
    (A.card = 2^(rk s A) ∨ B.card = 2^(rk s B))

variable {s u : Finset α} {A B C D : Finset (Finset α)} {x : α} {t : ℕ}

theorem Saturated.symm (sat : Saturated s A B) : Saturated s B A :=
  ⟨by rw [Nat.add_comm (rk s B)]; exact sat.1, sat.2.symm⟩

/-- If the projection loses any members, two of them differ exactly at x. -/
private theorem toggle_of_loss
    (loss : (B.image fun a => a.erase x).card ≠ B.card) :
    ∃ a ∈ B, x ∉ a ∧ insert x a ∈ B := by
  by_contra! no
  apply loss
  apply card_image_iff.mpr
  intro a ha d hd eq
  change a.erase x = d.erase x at eq
  by_cases xa : x ∈ a <;> by_cases xd : x ∈ d
  · exact (insert_erase xa).symm.trans ((congrArg (insert x) eq).trans (insert_erase xd))
  · rw [erase_eq_of_notMem xd] at eq
    exact (no d hd xd (by rw [← eq, insert_erase xa]; exact ha)).elim
  · rw [erase_eq_of_notMem xa] at eq
    exact (no a ha xa (by rw [eq, insert_erase xd]; exact hd)).elim
  · rwa [erase_eq_of_notMem xa,erase_eq_of_notMem xd] at eq

/-- When just one family doubles, its rank gains exactly one and the other
rank stays fixed. The disjoint-chart bound leaves no further room. -/
private theorem restore (size : u.card + 1 = s.card)
    (bound : rk s A + rk s B < s.card) (sat : Saturated u C D)
    (gain : rk u C < rk s A) (mono : rk u D ≤ rk s B)
    (ac : A.card = 2 * C.card) (bd : B.card = D.card) : Saturated s A B := by
  obtain ⟨total,full⟩ := sat
  have ra : rk s A = rk u C + 1 := by omega
  have rb : rk s B = rk u D := by omega
  refine ⟨by omega,?_⟩
  rcases full with left | right
  · exact Or.inl (by rw [ra,pow_succ,ac,left,Nat.mul_comm])
  · exact Or.inr (by rw [rb,bd,right])

/-- Lift an extremal pair through a weak-majority deletion. Strict doubling
below the threshold forces the smaller pair to be in the same regime. -/
theorem lift_equality (hx : x ∈ s) (ha : OnGround s A) (hb : OnGround s B)
    (h : Cross A B t) (ht : 0 < t) (hn : 2*t ≤ s.card+1)
    (eq : (A.card : ℚ)*B.card = opt s.card t)
    (weak : A.card ≤ 2*(A.filter (fun a => x ∉ a)).card)
    (ih : ∀ {u : Finset α} {C D : Finset (Finset α)}, u.card+1 = s.card →
      OnGround u C → OnGround u D → Cross C D t →
      ((C.card : ℚ)*D.card ≤ opt u.card t ∧
        ((C.card : ℚ)*D.card = opt u.card t → 2*t ≤ u.card+1 → Saturated u C D))) :
    Saturated s A B := by
  let u := s.erase x
  let C := A.filter (fun a => x ∉ a)
  let D := B.image (fun d => d.erase x)
  have size : u.card+1 = s.card := card_erase_add_one hx
  have hp : 0 < A.card * B.card := by
    have pos := opt_pos (show t ≤ s.card by omega)
    rw [← eq] at pos
    exact_mod_cast pos
  have pa := pos_of_mul_pos_left hp (Nat.zero_le _)
  have pb := pos_of_mul_pos_right hp (Nat.zero_le _)
  have bound : rk s A + rk s B < s.card := by
    obtain ⟨I,J,w,b,v,c,H,K,_,lt⟩ := exists_disjoint_charts s A B t ht
      (card_pos.mp pa) (card_pos.mp pb) ha hb h
    rwa [H.rank,K.rank]
  have hc : OnGround u C := by
    intro a ac i ia
    obtain ⟨aa,xa⟩ := mem_filter.mp ac
    exact mem_erase.mpr ⟨fun e => xa (e ▸ ia),ha a aa ia⟩
  have hd : OnGround u D := by
    intro d dd
    obtain ⟨b,bb,rfl⟩ := mem_image.mp dd
    exact erase_subset_erase x (hb b bb)
  have cross : Cross C D t := by
    intro a ac d dd
    obtain ⟨aa,xa⟩ := mem_filter.mp ac
    obtain ⟨b,bb,rfl⟩ := mem_image.mp dd
    have e : a ∩ b.erase x = a ∩ b := by
      ext i
      by_cases ix : i = x
      · simp [ix,xa]
      · simp [ix]
    rw [e,h a aa b bb]
  have lower : A.card * B.card ≤ 2 * (C.card * D.card) := by
    obtain ⟨U,V,ua,vd,avoid,_,_,le⟩ := delete_not_majority A B x t h weak
    have uc : U ⊆ C := fun a hm => mem_filter.mpr ⟨ua hm,avoid a hm⟩
    exact le.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (card_le_card uc) (card_le_card vd)))
  obtain ⟨upper,step⟩ := ih size hc hd cross
  have low : (A.card : ℚ)*B.card ≤ 2*((C.card : ℚ)*D.card) := by exact_mod_cast lower
  have dbl := opt_double u.card t
  rw [size] at dbl
  have high : 2*t ≤ u.card+1 := by
    by_contra! hn'
    have lt := opt_double_strict (show t ≤ u.card+1 by omega)
      (show u.card+2 ≤ 2*t by omega)
    rw [size] at lt
    linarith only [lt,eq,low,upper]
  have sat := step (by linarith only [eq,low,upper,dbl]) high
  have prod : A.card * B.card = 2 * (C.card * D.card) := by
    have e : (A.card : ℚ)*B.card = 2*((C.card : ℚ)*D.card) := by
      linarith only [eq,low,upper,dbl]
    exact_mod_cast e
  by_cases same : D.card = B.card
  · rw [same,← Nat.mul_assoc] at prod
    have ac := Nat.eq_of_mul_eq_mul_right pb prod
    have active : ∃ a ∈ A, x ∈ a := by
      by_contra! no
      have e : C = A := filter_true_of_mem no
      rw [e] at ac
      omega
    obtain ⟨a,ac'⟩ := card_pos.mp (show 0 < C.card by omega)
    exact restore size bound sat (rk_lt_of_avoid hx active ⟨a,mem_filter.mp ac'⟩)
      rk_le_of_project ac same.symm
  · obtain ⟨d,db,xd,idb⟩ := toggle_of_loss same
    have avoid (a) (aa : a ∈ A) : x ∉ a := by
      intro xa
      have e := h a aa _ idb
      rw [inter_insert_of_mem xa,card_insert_of_notMem (by simp [xd]), h a aa d db] at e
      omega
    have ac : C = A := filter_true_of_mem avoid
    rw [ac,mul_left_comm] at prod
    have bd := Nat.eq_of_mul_eq_mul_left pa prod
    exact (restore size (by rw [Nat.add_comm]; exact bound : rk s B + rk s A < s.card)
      sat.symm (rk_lt_of_toggle hx ⟨d,db,xd,idb⟩) rk_le_of_avoid bd
      (congrArg card ac.symm)).symm

#print axioms lift_equality

end KiwiLean.R011
