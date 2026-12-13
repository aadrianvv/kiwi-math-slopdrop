import KiwiLean.R011Cube

namespace KiwiLean.R011
open Finset
variable {α : Type} [DecidableEq α]
variable {s I J : Finset α} {A B : Finset (Finset α)}
    {D E : α → Finset α} {p q : α → ℝ} {t : ℕ}

private theorem together (mb : Maj s B) {x y : α} (hx : x ∈ s) (hy : y ∈ s) :
    ∃ b ∈ B, x ∈ b ∧ y ∈ b := by
  let X := B.filter (fun b => x ∈ b)
  let Y := B.filter (fun b => y ∈ b)
  have hc := card_union_add_card_inter X Y
  have hu := card_le_card (show X ∪ Y ⊆ B from union_subset (filter_subset ..) (filter_subset ..))
  have ax : B.card < 2 * X.card := mb x hx
  have ay : B.card < 2 * Y.card := mb y hy
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (X ∩ Y).card by omega)
  obtain ⟨bx,by'⟩ := mem_inter.mp hb
  exact ⟨b,(mem_filter.mp bx).1,(mem_filter.mp bx).2,(mem_filter.mp by').2⟩

private theorem sum_bit (a b : Finset α) :
    (∑ x ∈ a, bit b x) = ((a ∩ b).card : ℝ) := by
  have h : a ∩ b = a.filter (fun x => x ∈ b) := by ext; simp
  simp [bit,h]

private theorem swap_cross (h : Cross A B t) : Cross B A t := by
  intro b hb a ha
  rw [inter_comm,h a ha b hb]

private theorem shape (a : Cube s A I D p) (mb : Maj s B) (h : Cross A B t)
    {i : α} (hi : i ∈ I) : (D i).card = 2 ∨ 4 ≤ (D i).card := by
  obtain ⟨hne,v,hv,ort⟩ := a.signs i hi
  have eq (b) (hb : b ∈ B) : ∑ x ∈ D i, v x * bit b x = 0 :=
    ort (bit b) t (fun u hu => by rw [sum_bit,h u hu b hb])
  have pos := card_pos.mpr hne
  by_cases ho : (D i).card = 1
  · obtain ⟨x,hx⟩ := card_eq_one.mp ho
    have xi : x ∈ D i := by simp [hx]
    obtain ⟨b,hb,bx,_⟩ := together mb (a.sub i hi xi) (a.sub i hi xi)
    have hz : v x = 0 := by simpa [hx,bit,bx] using eq b hb
    rcases hv x xi with h|h <;> linarith
  by_cases ht : (D i).card = 3
  · have opp (x y z : α) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
        (du : D i = {x,y,z}) : v x ≠ v y := by
      have xi : x ∈ D i := by simp [du]
      have yi : y ∈ D i := by simp [du]
      have zi : z ∈ D i := by simp [du]
      obtain ⟨b,hb,bx,by'⟩ := together mb (a.sub i hi xi) (a.sub i hi yi)
      have hz := eq b hb
      simp [du,xy,xz,yz] at hz
      simp [bit,bx,by'] at hz
      intro vx
      rcases hv x xi with h₁|h₁ <;> rcases hv z zi with h₂|h₂ <;>
        split at hz <;> linarith
    obtain ⟨x,y,z,xy,xz,yz,du⟩ := card_eq_three.mp ht
    have e₁ := opp x y z xy xz yz du
    have e₂ := opp x z y xz xy yz.symm (by rw [du]; ext; simp; tauto)
    have e₃ := opp y z x yz xy.symm xz.symm (by rw [du]; ext; simp; tauto)
    rcases hv x (by simp [du]) with h₁|h₁ <;>
      rcases hv y (by simp [du]) with h₂|h₂ <;>
      rcases hv z (by simp [du]) with h₃|h₃ <;> grind
  omega

/-- On a two-point direction every linear functional constant on the family
has identical coefficients at its endpoints. -/
private theorem swap_coeff (a : Cube s A I D p) (mb : Maj s B) (h : Cross A B t)
    {i x : α} (hi : i ∈ I) (hc : (D i).card = 2) (hx : x ∈ D i) :
    ∃ y ≠ x, ∀ (u : α → ℝ) (c : ℝ), (∀ r ∈ A, (∑ z ∈ r, u z) = c) → u x = u y := by
  have h₁ : ((D i).erase x).card = 1 := by rw [card_erase_of_mem hx,hc]
  obtain ⟨y,hy⟩ := card_eq_one.mp h₁
  obtain ⟨hne,yi⟩ := mem_erase.mp (show y ∈ (D i).erase x by simp [hy])
  have du : D i = {x,y} := by rw [← hy,insert_erase hx]
  obtain ⟨_,v,hv,ort⟩ := a.signs i hi
  obtain ⟨b,hb,bx,by'⟩ := together mb (a.sub i hi hx) (a.sub i hi yi)
  have eq := ort (bit b) t (fun r hr => by rw [sum_bit,h r hr b hb])
  simp [du,hne.symm,bit,bx,by'] at eq
  refine ⟨y,hne,fun u c hu => ?_⟩
  have hz := ort u c hu
  simp [du,hne.symm] at hz
  have vy : v y = -v x := by linarith
  rw [vy,neg_mul,← sub_eq_add_neg,← mul_sub] at hz
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (by
    rcases hv x hx with h|h <;> linarith))

private theorem no_common_swap (a : Cube s A I D p) (b : Cube s B J E q)
    (ma : Maj s A) (mb : Maj s B) (h : Cross A B t)
    {i j x : α} (hi : i ∈ I) (hj : j ∈ J) (di : (D i).card = 2) (ej : (E j).card = 2)
    (xi : x ∈ D i) (xj : x ∈ E j) : False := by
  obtain ⟨y,hy,ca⟩ := swap_coeff a mb h hi di xi
  obtain ⟨z,hz,cb⟩ := swap_coeff b ma (swap_cross h) hj ej xj
  let u := fun w => bit {x} w - bit {y} w
  have eq (r) (hr : r ∈ B) : (∑ w ∈ r, u w) = 0 := by
    have hh := ca (bit r) t (fun l hl => by rw [sum_bit,h l hl r hr])
    simpa [u,sum_sub_distrib,bit,sub_eq_zero] using hh
  have ne := cb u 0 eq
  by_cases hyz : z = y <;> norm_num [u,bit,hy,hy.symm,hz,hyz] at ne

private noncomputable def fee (I : Finset α) (D : α → Finset α) (x : α) : ℝ :=
  if ∃ i ∈ I, x ∈ D i ∧ (D i).card = 2 then 1/2
  else if x ∈ I.biUnion D then 1/4 else 0

private theorem total_fee (a : Cube s A I D p) (mb : Maj s B) (h : Cross A B t) :
    (I.card : ℝ) ≤ ∑ x ∈ s, fee I D x := by
  have sub : I.biUnion D ⊆ s := by
    intro x hx
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
    exact a.sub i hi hx
  have dis : (I : Set α).PairwiseDisjoint D := fun _ hi _ hj ne => a.dis _ hi _ hj ne
  calc
    (I.card : ℝ) = ∑ _ ∈ I, (1 : ℝ) := by simp
    _ ≤ ∑ i ∈ I, ∑ x ∈ D i, fee I D x := by
      refine sum_le_sum fun i hi => ?_
      rcases shape a mb h hi with h₂|h₄
      · calc
          (1 : ℝ) = ∑ _ ∈ D i, (1/2 : ℝ) := by norm_num [h₂]
          _ ≤ _ := sum_le_sum fun x hx => by
            rw [fee,ite_eq_left (show ∃ j ∈ I, x ∈ D j ∧ (D j).card = 2 from ⟨i,hi,hx,h₂⟩)]
      · calc
          (1 : ℝ) ≤ ∑ _ ∈ D i, (1/4 : ℝ) := by
            have hc : 4 ≤ ((D i).card : ℝ) := by exact_mod_cast h₄
            simp
            linarith
          _ ≤ _ := sum_le_sum fun x hx => by
            have hm : x ∈ I.biUnion D := mem_biUnion.mpr ⟨i,hi,hx⟩
            rw [fee,ite_eq_left hm]
            split <;> norm_num
    _ = ∑ x ∈ I.biUnion D, fee I D x := (sum_biUnion dis).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => by
      unfold fee
      split_ifs <;> norm_num

private theorem fee_at (a : Cube s A I D p) (x : α) :
    fee I D x = 0 ∨ (p x = 1/2 ∧ fee I D x ≤ 1/2 ∧
      (fee I D x ≤ 1/4 ∨ ∃ i ∈ I, x ∈ D i ∧ (D i).card = 2)) := by
  unfold fee
  split
  · next hx =>
      obtain ⟨i,hi,xi,hc⟩ := hx
      exact Or.inr ⟨a.half i hi x xi,le_rfl,Or.inr ⟨i,hi,xi,hc⟩⟩
  split
  · next hx =>
      obtain ⟨i,hi,xi⟩ := mem_biUnion.mp hx
      exact Or.inr ⟨a.half i hi x xi,by norm_num,Or.inl le_rfl⟩
  exact Or.inl rfl

private theorem half_card (a : Cube s A I D p) (mb : Maj s B) (h : Cross A B t) :
    2 * I.card ≤ s.card := by
  have h₁ := total_fee a mb h
  have h₂ : (∑ x ∈ s, fee I D x) ≤ ∑ _ ∈ s, (1/2 : ℝ) := by
    refine sum_le_sum fun x _ => ?_
    rcases fee_at a x with hz|⟨_,hl,_⟩
    · norm_num [hz]
    exact hl
  simp at h₂
  have hm : (2 : ℝ) * I.card ≤ s.card := by linarith
  exact_mod_cast hm

private theorem midpoint (a : Cube s A I D p) (b : Cube s B J E q)
    (hb : OnGround s B) (h : Cross A B t) :
    (∑ x ∈ s, p x * q x) = t := by
  simp_rw [mul_comm (p _) (q _)]
  apply b.aff
  intro r hr
  have hh := a.aff (bit r) t (fun l hl => by rw [sum_bit,h l hl r hr])
  simpa [bit,inter_eq_right.mpr (hb r hr)] using hh

/-- Each disjoint free direction costs one unit of the complement of the
intersection. A two-point swap charges half per coordinate. Other directions
have at least four points and only need a quarter per coordinate. -/
theorem charge (a : Cube s A I D p) (b : Cube s B J E q)
    (_ha : OnGround s A) (hb : OnGround s B) (ma : Maj s A) (mb : Maj s B)
    (h : Cross A B t) : t + I.card + J.card ≤ s.card ∧
    2 * I.card ≤ s.card ∧ 2 * J.card ≤ s.card := by
  refine ⟨?_,half_card a mb h,half_card b ma (swap_cross h)⟩
  have hf (x) (hx : x ∈ s) : p x * q x + fee I D x + fee J E x ≤ 1 := by
    obtain ⟨pl,pu⟩ := a.bound x hx
    obtain ⟨ql,qu⟩ := b.bound x hx
    rcases fee_at a x with fa|⟨px,fi,si⟩ <;>
      rcases fee_at b x with fb|⟨qx,fj,sj⟩
    · nlinarith
    · rw [fa,qx]; linarith
    · rw [fb,px]; linarith
    · rw [px,qx]
      rcases si with h₁|⟨i,hi,xi,di⟩
      · linarith
      rcases sj with h₂|⟨j,hj,xj,ej⟩
      · linarith
      exact (no_common_swap a b ma mb h hi hj di ej xi xj).elim
  have hl := sum_le_sum hf
  rw [sum_add_distrib,sum_add_distrib,midpoint a b hb h] at hl
  simp at hl
  have hn : (t : ℝ) + I.card + J.card ≤ s.card := by
    linarith [total_fee a mb h,total_fee b ma (swap_cross h)]
  exact_mod_cast hn

#print axioms charge
end KiwiLean.R011
