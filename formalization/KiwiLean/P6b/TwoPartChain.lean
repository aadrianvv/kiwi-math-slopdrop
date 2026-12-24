import KiwiLean.P6a.Rates
import KiwiLean.P6c.SparseSwap
import KiwiLean.P6b.TwoPartSegment

/-! P6b, two-part corrections: genuine lower-extremum construction.
The two chains have lengths q+1+m and j, the pivot is at position q,
and the pivot is incomparable with exactly the first h right vertices. -/
namespace KiwiLean.P6b.TwoPart
open KiwiLean.P6a KiwiLean.P6c Finset
open scoped Classical
noncomputable section

variable {M j : ℕ}

private def segLE (s : Fin M) (w : Fin (j+1)) :
    Fin M ⊕ Fin j → Fin M ⊕ Fin j → Prop
  | .inl a, .inl b => a ≤ b
  | .inr a, .inr b => a ≤ b
  | .inl a, .inr b => a < s ∨ (a = s ∧ w.val ≤ b.val)
  | .inr _, .inl _ => False

@[instance_reducible] private def segOrder (s : Fin M) (w : Fin (j+1)) :
    PartialOrder (Fin M ⊕ Fin j) where
  le := segLE s w
  lt := fun x y ↦ segLE s w x y ∧ ¬segLE s w y x
  le_refl := by intro x; cases x <;> exact le_rfl
  le_trans := by
    rintro (a | a) (b | b) (c | c) <;> simp [segLE] <;> omega
  le_antisymm := by
    rintro (a | a) (b | b) <;> simp [segLE] <;> omega

private def miss (s : Fin M) (w : Fin (j+1)) : Fin M ⊕ Fin j → Fin M ⊕ Fin j → Prop
  | .inl a, .inr b => s < a ∨ (a = s ∧ b.val < w.val)
  | _, _ => False

private def below (w : Fin (j+1)) : Finset (Fin j) := univ.filter (fun b ↦ b.val < w.val)

private theorem below_card (w : Fin (j+1)) : (below w).card = w.val := by
  by_cases hw : w.val < j
  · have hs : below w = Iio (⟨w.val,hw⟩ : Fin j) := by
      ext b
      rw [below,mem_filter,mem_Iio]
      exact ⟨fun h ↦ h.2,fun h ↦ ⟨mem_univ _,h⟩⟩
    rw [hs,Fin.card_Iio]
  · have hs : below w = univ := by
      ext b
      rw [below,mem_filter]
      exact ⟨And.left,fun h ↦ ⟨h,by omega⟩⟩
    rw [hs,card_univ,Fintype.card_fin]
    omega

private theorem miss_count (s : Fin M) (w : Fin (j+1)) :
    (∑ x, ∑ y, if miss s w x y then 1 else 0 : ℕ) = (M-1-s.val)*j+w.val := by
  have row (a : Fin M) :
      (∑ b : Fin j, if miss s w (.inl a) (.inr b) then 1 else 0 : ℕ) =
        (if s < a then j else 0) + (if a = s then w.val else 0) := by
    have e (b : Fin j) : (if miss s w (.inl a) (.inr b) then 1 else 0 : ℕ) =
        (if s < a ∨ (a = s ∧ b.val < w.val) then 1 else 0) := by
      by_cases h : s < a ∨ (a = s ∧ b.val < w.val)
      · rw [ite_eq_left (show miss s w (.inl a) (.inr b) from h),ite_eq_left h]
      · rw [ite_eq_right (show ¬miss s w (.inl a) (.inr b) from h),ite_eq_right h]
    simp_rw [e]
    by_cases ha : a = s
    · subst a
      simp only [lt_self_iff_false,true_and,false_or,ite_false,ite_true,zero_add]
      rw [sum_boole,Nat.cast_id]
      exact below_card w
    · by_cases hb : s < a <;> simp [ha,hb]
  have noR (a : Fin j) (y : Fin M ⊕ Fin j) :
      (if miss s w (.inr a) y then 1 else 0 : ℕ) = 0 := by
    cases y <;> simp [miss]
  have noL (a b : Fin M) : (if miss s w (.inl a) (.inl b) then 1 else 0 : ℕ) = 0 :=
    ite_eq_right (by simp [miss])
  simp only [Fintype.sum_sum_type,noR,noL,row,sum_const_zero,zero_add]
  rw [sum_add_distrib,← sum_filter]
  have he : univ.filter (fun a ↦ s < a) = Ioi s := by ext; simp
  rw [he,sum_const,Fin.card_Ioi,smul_eq_mul]
  simp

private theorem one_indicator (p q r z t : Prop)
    [Decidable p] [Decidable q] [Decidable r] [Decidable z] [Decidable t]
    (H : (p ∧ ¬q ∧ ¬r ∧ ¬z ∧ ¬t) ∨ (¬p ∧ q ∧ ¬r ∧ ¬z ∧ ¬t) ∨
      (¬p ∧ ¬q ∧ r ∧ ¬z ∧ ¬t) ∨ (¬p ∧ ¬q ∧ ¬r ∧ z ∧ ¬t) ∨ (¬p ∧ ¬q ∧ ¬r ∧ ¬z ∧ t)) :
    ((if p then 1 else 0) + (if q then 1 else 0) +
      ((if r then 1 else 0) + (if z then 1 else 0)) + (if t then 1 else 0) : ℕ) = 1 := by
  rcases H with ⟨a,b,c,d,e⟩ | ⟨a,b,c,d,e⟩ | ⟨a,b,c,d,e⟩ |
    ⟨a,b,c,d,e⟩ | ⟨a,b,c,d,e⟩ <;> simp [a,b,c,d,e]

private theorem seg_count (s : Fin M) (w : Fin (j+1)) :
    let _ := segOrder s w
    comparisons (Fin M ⊕ Fin j) + ((M-1-s.val)*j+w.val) = (M+j).choose 2 := by
  let _ := segOrder s w
  let V := Fin M ⊕ Fin j
  let _ : LT V := ⟨fun x y ↦ segLE s w x y ∧ ¬segLE s w y x⟩
  have hlt (x y : V) : x < y ↔ segLE s w x y ∧ ¬segLE s w y x := Iff.rfl
  have A : (∑ x : V, ∑ y : V, if x < y then 1 else 0 : ℕ) = comparisons V := by
    rw [← Fintype.sum_prod_type (fun p : V × V ↦ if p.1 < p.2 then 1 else 0),
      sum_boole,Nat.cast_id]
    rfl
  have A' : (∑ x : V, ∑ y : V, if y < x then 1 else 0 : ℕ) = comparisons V := by
    rw [sum_comm]
    exact A
  have B : (∑ x : V, ∑ y : V, if miss s w x y then 1 else 0 : ℕ) =
      (M-1-s.val)*j+w.val := miss_count s w
  have B' : (∑ x : V, ∑ y : V, if miss s w y x then 1 else 0 : ℕ) =
      (M-1-s.val)*j+w.val := by
    rw [sum_comm]
    exact B
  have D : (∑ x : V, ∑ y : V, if x = y then 1 else 0 : ℕ) = M+j := by simp [V]
  have C : (∑ _x : V, ∑ _y : V, 1 : ℕ) = (M+j)^2 := by simp [V,sq]
  have point (x y : V) :
      ((if x < y then 1 else 0) + (if y < x then 1 else 0) +
       ((if miss s w x y then 1 else 0) + (if miss s w y x then 1 else 0)) +
       (if x = y then 1 else 0) : ℕ) = 1 := by
    apply one_indicator
    rw [hlt,hlt]
    rcases x with a | a <;> rcases y with b | b
    · rcases lt_trichotomy a b with h|h|h
      · exact Or.inl ⟨⟨h.le,h.not_ge⟩,fun hx ↦ h.not_ge hx.1,fun hx ↦ hx,fun hx ↦ hx,
          fun e ↦ h.ne (Sum.inl.inj e)⟩
      · subst b
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨fun hx ↦ hx.2 hx.1,fun hx ↦ hx.2 hx.1,
          fun hx ↦ hx,fun hx ↦ hx,rfl⟩)))
      · exact Or.inr (Or.inl ⟨fun hx ↦ h.not_ge hx.1,⟨h.le,h.not_ge⟩,
          fun hx ↦ hx,fun hx ↦ hx,fun e ↦ h.ne (Sum.inl.inj e.symm)⟩)
    · simp [segLE,miss]; omega
    · simp [segLE,miss]; omega
    · rcases lt_trichotomy a b with h|h|h
      · exact Or.inl ⟨⟨h.le,h.not_ge⟩,fun hx ↦ h.not_ge hx.1,fun hx ↦ hx,fun hx ↦ hx,
          fun e ↦ h.ne (Sum.inr.inj e)⟩
      · subst b
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨fun hx ↦ hx.2 hx.1,fun hx ↦ hx.2 hx.1,
          fun hx ↦ hx,fun hx ↦ hx,rfl⟩)))
      · exact Or.inr (Or.inl ⟨fun hx ↦ h.not_ge hx.1,⟨h.le,h.not_ge⟩,
          fun hx ↦ hx,fun hx ↦ hx,fun e ↦ h.ne (Sum.inr.inj e.symm)⟩)
  have P := congrArg (fun F : V → V → ℕ ↦ ∑ x, ∑ y, F x y)
    (funext fun x ↦ funext (point x))
  simp only [sum_add_distrib,A,A',B,B',D,C] at P
  have T : 2 * (comparisons V + ((M-1-s.val)*j+w.val)) + (M+j) = (M+j)^2 := by
    omega
  have T' : 2 * ((comparisons V : ℝ) + (((M-1-s.val)*j+w.val : ℕ) : ℝ)) +
      ((M+j:ℕ) : ℝ) = ((M+j:ℕ) : ℝ)^2 := by exact_mod_cast T
  have E : (comparisons V : ℝ) + (((M-1-s.val)*j+w.val : ℕ) : ℝ) =
      ((M+j).choose 2 : ℝ) := by
    rw [Nat.cast_choose_two]
    linarith only [T']
  exact_mod_cast E

private abbrev Lab (M j : ℕ) := (Fin M ⊕ Fin j) ≃ Fin (Fintype.card (Fin M ⊕ Fin j))

private def left (e : Lab M j) (a : Fin M) : ℕ := (e (.inl a)).val
private def right (e : Lab M j) (b : Fin j) : ℕ := (e (.inr b)).val
private def mask (e : Lab M j) : Finset ℕ := univ.image (left e)

private theorem right_range (e : Lab M j) :
    Set.range (right e) = {r | r < Fintype.card (Fin M ⊕ Fin j) ∧ r ∉ mask e} := by
  ext r
  constructor
  · rintro ⟨b,rfl⟩
    refine ⟨(e (.inr b)).isLt,?_⟩
    intro hr
    obtain ⟨a,_,ha⟩ := mem_image.mp hr
    have H : Sum.inl a = Sum.inr b := e.injective (Fin.ext ha)
    cases H
  · rintro ⟨hr,hm⟩
    obtain ⟨a|b,he⟩ := e.surjective ⟨r,hr⟩
    · exact (hm (mem_image.mpr ⟨a,mem_univ _,congrArg Fin.val he⟩)).elim
    · exact ⟨b,congrArg Fin.val he⟩

private theorem mask_inj {e f : Lab M j}
    (le' : StrictMono (left e)) (lf : StrictMono (left f))
    (re : StrictMono (right e)) (rf : StrictMono (right f)) (h : mask e = mask f) :
    e = f := by
  have hr (g : Lab M j) : Set.range (left g) = ↑(mask g) := by
    ext x; simp [mask]
  have L := (le'.range_inj_of_wellFoundedLT lf).mp (by rw [hr,hr,h])
  have R := (re.range_inj_of_wellFoundedLT rf).mp (by rw [right_range,right_range,h])
  apply Equiv.ext
  rintro (a|b)
  · exact Fin.ext (congrFun L a)
  · exact Fin.ext (congrFun R b)

private theorem mask_prefix (e : Lab M j) (s : Fin M)
    (hl : StrictMono (left e)) (hh : ∀ a b, a < s → left e a < right e b) :
    range s.val ⊆ mask e := by
  intro r hr
  have h := mem_range.mp hr
  have hu : r < Fintype.card (Fin M ⊕ Fin j) := by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
    omega
  by_contra hn
  obtain ⟨b,hb⟩ := show r ∈ Set.range (right e) by rw [right_range]; exact ⟨hu,hn⟩
  have sub : (Iio s).image (left e) ⊆ range r := by
    intro t ht
    obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
    exact mem_range.mpr ((hh a b (mem_Iio.mp ha)).trans_eq hb)
  have hc := card_le_card sub
  rw [card_image_of_injective _ hl.injective,Fin.card_Iio,card_range] at hc
  exact h.not_ge hc

private theorem mask_pivot (e : Lab M j) (s : Fin M) (w : Fin (j+1))
    (hl : StrictMono (left e)) (hh : ∀ b : Fin j, w.val ≤ b.val → left e s < right e b) :
    s.val ≤ left e s ∧ left e s ≤ s.val+w.val := by
  constructor
  · have sub : (Iio s).image (left e) ⊆ range (left e s) := by
      intro t ht
      obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
      exact mem_range.mpr (hl (mem_Iio.mp ha))
    simpa only [card_image_of_injective _ hl.injective,Fin.card_Iio,card_range] using
      card_le_card sub
  · have sub : range (left e s) ⊆ (Iio s).image (left e) ∪ (below w).image (right e) := by
      intro t ht
      have h := mem_range.mp ht
      obtain ⟨a|b,he⟩ := e.surjective ⟨t,h.trans (e (.inl s)).isLt⟩
      · have ha : left e a = t := congrArg Fin.val he
        exact mem_union_left _ (mem_image.mpr
          ⟨a,mem_Iio.mpr (hl.lt_iff_lt.mp (ha.trans_lt h)),ha⟩)
      · have hb : right e b = t := congrArg Fin.val he
        have hbw : b.val < w.val := lt_of_not_ge (fun hw ↦ (hh b hw).not_ge (hb.trans_lt h).le)
        exact mem_union_right _ (mem_image.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,hbw⟩,hb⟩)
    have hc := (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add card_image_le card_image_le))
    simpa only [card_range,Fin.card_Iio,below_card] using hc

private def possibilities (n q m h : ℕ) : Finset (Finset ℕ) :=
  (Ico q n).powersetCard (m+1) \ (Ico (q+h+1) n).powersetCard (m+1)

private theorem possibilities_card (m q : ℕ) (w : Fin (j+1)) :
    (possibilities (m+j+(q+1)) q m w.val).card = placements m j w.val := by
  have sub : Ico (q+w.val+1) (m+j+(q+1)) ⊆ Ico q (m+j+(q+1)) := by
    intro x hx
    exact mem_Ico.mpr ⟨le_trans (by omega) (mem_Ico.mp hx).1,(mem_Ico.mp hx).2⟩
  rw [possibilities,card_sdiff_of_subset (powersetCard_mono sub),card_powersetCard,
    card_powersetCard,Nat.card_Ico,Nat.card_Ico,
    show m+j+(q+1)-q = m+j+1 by omega,
    show m+j+(q+1)-(q+w.val+1) = m+j-w.val by omega,
    ← placements_hockey m j w.val (by omega),Nat.add_sub_cancel]

private theorem seg_extensions (m q : ℕ) (w : Fin (j+1)) :
    let _ := segOrder (⟨q,by omega⟩ : Fin (q+1+m)) w
    extensions (Fin (q+1+m) ⊕ Fin j) ≤ placements m j w.val := by
  let s : Fin (q+1+m) := ⟨q,by omega⟩
  let _ := segOrder s w
  let V := Fin (q+1+m) ⊕ Fin j
  let E := {e : Lab (q+1+m) j // @StrictMono V _ (segOrder s w).toPreorder _ e}
  have L (e : E) : StrictMono (left e.val) := by
    intro a b hab
    exact e.property (a := .inl a) (b := .inl b) ⟨hab.le,hab.not_ge⟩
  have R (e : E) : StrictMono (right e.val) := by
    intro a b hab
    exact e.property (a := .inr a) (b := .inr b) ⟨hab.le,hab.not_ge⟩
  have cross (e : E) (a : Fin (q+1+m)) (b : Fin j)
      (h : a < s ∨ (a = s ∧ w.val ≤ b.val)) : left e.val a < right e.val b := by
    exact e.property (a := .inl a) (b := .inr b) ⟨h,fun h' ↦ h'⟩
  have hprefix (e : E) : range q ⊆ mask e.val :=
    mask_prefix e.val s (L e) (fun a b ha ↦ cross e a b (.inl ha))
  have HE : extensions V = Fintype.card E := by
    exact (rankExtension_card (V := V)).symm.trans (Nat.card_eq_fintype_card (α := E))
  change extensions V ≤ placements m j w.val
  rw [HE,← card_univ,← possibilities_card m q w]
  refine card_le_card_of_injOn (fun e : E ↦ mask e.val \ range q) ?_ ?_
  · intro e _
    have hp : q ≤ left e.val s ∧ left e.val s ≤ q+w.val :=
      mask_pivot e.val s w (L e) (fun b hb ↦ cross e s b (.inr ⟨rfl,hb⟩))
    refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨?_,?_⟩,?_⟩
    · intro r hr
      obtain ⟨ha,hb⟩ := mem_sdiff.mp hr
      obtain ⟨a,_,rfl⟩ := mem_image.mp ha
      refine mem_Ico.mpr ⟨le_of_not_gt (fun h ↦ hb (mem_range.mpr h)),?_⟩
      have hu : left e.val a < Fintype.card V := (e.val (.inl a)).isLt
      exact hu.trans_eq (by
        unfold V
        rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
        omega)
    · rw [card_sdiff_of_subset (hprefix e),mask,card_image_of_injective _ (L e).injective,
        card_univ,Fintype.card_fin,card_range]
      omega
    · intro h
      have hmem : left e.val s ∈ mask e.val \ range q :=
        mem_sdiff.mpr ⟨mem_image.mpr ⟨s,mem_univ _,rfl⟩,
          fun ha ↦ hp.1.not_gt (mem_range.mp ha)⟩
      have hbad := (mem_Ico.mp ((mem_powersetCard.mp h).1 hmem)).1
      omega
  · intro e _ f _ h
    apply Subtype.ext
    apply mask_inj (L e) (L f) (R e) (R f)
    exact (sdiff_union_of_subset (hprefix e)).symm.trans
      ((congrArg (fun u ↦ u ∪ range q) h).trans (sdiff_union_of_subset (hprefix f)))

/-- Here q counts the other isolates, besides the distinguished point.
An injection into placements suffices for the minimizing direction. -/
theorem lower_constructor (m q : ℕ) {h : ℕ} (hh : h ≤ j) :
    ∃ c e : ℕ, Realizes (m+j+(q+1)) c e ∧
      c + (m*j+h) = (m+j+(q+1)).choose 2 ∧ e ≤ placements m j h := by
  let s : Fin (q+1+m) := ⟨q,by omega⟩
  let w : Fin (j+1) := ⟨h,by omega⟩
  let _ := segOrder s w
  let V := Fin (q+1+m) ⊕ Fin j
  have hc : Fintype.card V = m+j+(q+1) := by
    unfold V
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
    omega
  refine ⟨comparisons V,extensions V,⟨V,inferInstance,inferInstance,segOrder s w,hc,rfl,rfl⟩,
    ?_,seg_extensions m q w⟩
  have he := seg_count s w
  rw [show q+1+m-1-s.val = m by dsimp [s]; omega,
    show q+1+m+j = m+j+(q+1) by omega] at he
  exact he

theorem lower_candidate (m q : ℕ) {h : ℕ} (hh : h ≤ j) {p : ℝ}
    (hd : (1-p)*((m+j+(q+1)).choose 2 : ℝ) ≤ ((m*j+h : ℕ) : ℝ)) :
    fMinus (m+j+(q+1)) p ≤ placements m j h := by
  obtain ⟨c,e,hR,hc,he⟩ := lower_constructor m q hh
  have H : (c : ℝ) + ((m*j+h : ℕ) : ℝ) = ((m+j+(q+1)).choose 2 : ℝ) := by
    exact_mod_cast hc
  have hmin : fMinus (m+j+(q+1)) p ≤ e :=
    Nat.sInf_le ⟨c,hR,by linarith only [H,hd]⟩
  exact hmin.trans he

#print axioms lower_constructor
#print axioms lower_candidate
end
end KiwiLean.P6b.TwoPart
