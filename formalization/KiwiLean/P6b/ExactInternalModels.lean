import KiwiLean.P6b.ExactInternalLower

/-! The two internal constructions on the very same ground set. Their
comparability and incomparability graphs agree exactly. -/
namespace KiwiLean.P6b.Exact
open KiwiLean.P6a KiwiLean.P6c Finset
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [DecidableEq V]

private def frontKey (T : Finset V) (x : V) :=
  if x ∈ T then (Fintype.equivFin V x).val
  else Fintype.card V + (Fintype.equivFin V x).val

private theorem frontKey_injective (T : Finset V) : Function.Injective (frontKey T) := by
  intro x y he
  apply (Fintype.equivFin V).injective
  apply Fin.ext
  have hx := (Fintype.equivFin V x).isLt
  have hy := (Fintype.equivFin V y).isLt
  unfold frontKey at he
  split at he <;> split at he <;> omega

private theorem frontKey_closed {T : Finset V} {x y : V} (h : frontKey T x < frontKey T y)
    (hy : y ∈ T) : x ∈ T := by
  by_contra hx
  rw [frontKey,frontKey,ite_eq_right hx,ite_eq_left hy] at h
  exact h.not_ge ((Fintype.equivFin V y).isLt.le.trans (Nat.le_add_right _ _))

@[instance_reducible]
private def localOrder (z : V) (T : Finset V) (hz : z ∉ T) : PartialOrder V :=
  let R (x y : V) := x = z ∧ y ∈ T
  let _ : IsStrictOrder V R :=
    { irrefl := by rintro x ⟨rfl,hx⟩; exact hz hx
      trans := by rintro x y w ⟨_,hy⟩ ⟨rfl,_⟩; exact (hz hy).elim }
  partialOrderOfSO R

@[instance_reducible]
private def chainOrder (c : V → I) (z : V) (T : Finset V) : PartialOrder V :=
  let R (x y : V) := c x = c y ∧ y ≠ z ∧
    ((x = z ∧ y ∉ T) ∨ (x ≠ z ∧ frontKey T x < frontKey T y))
  let _ : IsStrictOrder V R :=
    { irrefl := by
        rintro x ⟨_,hn,⟨he,_⟩|⟨_,hh⟩⟩
        · exact hn he
        · exact lt_irrefl _ hh
      trans := by
        rintro x y u ⟨hc,hn,h⟩ ⟨hc',hn',h'⟩
        have h₀ := (h'.resolve_left (fun hs ↦ hn hs.1)).2
        refine ⟨hc.trans hc',hn',?_⟩
        rcases h with ⟨hx,hy⟩|⟨hx,hy⟩
        · exact .inl ⟨hx,fun hu ↦ hy (frontKey_closed h₀ hu)⟩
        · exact .inr ⟨hx,hy.trans h₀⟩ }
  partialOrderOfSO R

omit [DecidableEq V] in
private theorem oriented_count [Nonempty V] [P : PartialOrder V] (c : V → I)
    (z : V) (T : Finset V) (hs : ∀ x y, (c x = c y ∧ x < y) ↔ x = z ∧ y ∈ T) :
    internalCount (compGraph V) c = T.card := by
  rw [← parallel_count,comparisonCount,Fintype.card_subtype]
  calc
    _ = (({z} : Finset V) ×ˢ T).card := by
      apply congrArg Finset.card
      ext ⟨x,y⟩
      simp only [mem_filter,mem_univ,true_and,mem_product,mem_singleton]
      exact hs x y
    _ = T.card := by rw [card_product,card_singleton,one_mul]

theorem internal_models (c : V → I) (r : I → ℕ) (hr : Function.Injective r)
    (z : V) (T : Finset V) (hz : z ∉ T) (ht : ∀ x ∈ T, c x = c z) :
    ∃ P Q : PartialOrder V,
      @compGraph V P = (@compGraph V Q)ᶜ ∧
      missingCount (@compGraph V P) c = 0 ∧ internalCount (@compGraph V P) c = T.card ∧
      @Joined V I P c ∧ @UpperStar V I P c ∧ @LowerStar V I Q c := by
  let P := stackOrder (localOrder z T hz) c r
  let Q := chainOrder c z T
  let _ : Nonempty V := ⟨z⟩
  have hp (x y : V) : P.lt x y ↔ (x = z ∧ y ∈ T) ∨ r (c x) < r (c y) := by
    change ((c x = c y ∧ x = z ∧ y ∈ T) ∨ _) ↔ _
    exact or_congr ⟨And.right,fun h ↦ ⟨by rw [h.1,ht _ h.2],h⟩⟩ Iff.rfl
  have hq (x y : V) : Q.lt x y ↔ c x = c y ∧ y ≠ z ∧
      ((x = z ∧ y ∉ T) ∨ (x ≠ z ∧ frontKey T x < frontKey T y)) := Iff.rfl
  have hi (x y : V) : (c x = c y ∧ P.lt x y) ↔ x = z ∧ y ∈ T := by
    rw [hp]
    exact ⟨fun h ↦ h.2.resolve_right (fun hs ↦ hs.ne (congrArg r h.1)),
      fun h ↦ ⟨by rw [h.1,ht _ h.2],.inl h⟩⟩
  have hc (x y : V) (h : c x ≠ c y) : P.lt x y ↔ r (c x) < r (c y) := by
    rw [hp]
    exact or_iff_right (fun h' ↦ h (by rw [h'.1,ht _ h'.2]))
  have hj (x y : V) (h : c x ≠ c y) : (@compGraph V P).Adj x y :=
    (lt_or_gt_of_ne (hr.ne h)).imp (hc x y h).mpr (hc y x h.symm).mpr
  have hf (x y : V) (h : P.lt x y) : ¬Q.lt x y ∧ ¬Q.lt y x := by
    rw [hq,hq]
    constructor
    · rintro ⟨he,_,h'⟩
      obtain ⟨hx,hy⟩ := (hi _ _).mp ⟨he,h⟩
      exact h'.elim (fun k ↦ k.2 hy) (fun k ↦ k.1 hx)
    · rintro ⟨he,hn,_⟩
      exact hn ((hi _ _).mp ⟨he.symm,h⟩).1
  have haway (x y : V) (he : c x = c y) (hx : x ≠ z) (hy : y ≠ z) (hne : x ≠ y) :
      (@compGraph V Q).Adj x y :=
    (lt_or_gt_of_ne ((frontKey_injective T).ne hne)).imp
      (fun h ↦ (hq _ _).mpr ⟨he,hy,.inr ⟨hx,h⟩⟩)
      (fun h ↦ (hq _ _).mpr ⟨he.symm,hx,.inr ⟨hy,h⟩⟩)
  refine ⟨P,Q,?_,(missing_zero _ _).mpr hj,?_,⟨r,hr,hc⟩,
    ⟨z,.inl fun x y he h ↦ ((hi _ _).mp ⟨he,h⟩).1⟩,?_⟩
  · ext x y
    constructor
    · intro h
      refine ⟨h.ne,?_⟩
      rcases h with h|h
      · exact fun g ↦ g.elim (hf x y h).1 (hf x y h).2
      · exact fun g ↦ g.elim (hf y x h).2 (hf y x h).1
    · rintro ⟨hne,hn⟩
      by_cases he : c x = c y
      · by_cases hx : x = z
        · have hy : y ≠ z := fun hy ↦ hne (hx.trans hy.symm)
          have hy' : y ∈ T := by
            by_contra ht'
            exact hn (.inl ((hq _ _).mpr ⟨he,hy,.inl ⟨hx,ht'⟩⟩))
          exact .inl ((hp _ _).mpr (.inl ⟨hx,hy'⟩))
        by_cases hy : y = z
        · have hx' : x ∈ T := by
            by_contra ht'
            exact hn (.inr ((hq _ _).mpr ⟨he.symm,hx,.inl ⟨hy,ht'⟩⟩))
          exact .inr ((hp _ _).mpr (.inl ⟨hy,hx'⟩))
        exact (hn (haway _ _ he hx hy hne)).elim
      exact hj x y he
  · let _ := P
    exact oriented_count c z T hi
  · let _ := Q
    refine ⟨z,?_,consecutive_pivot z⟩
    intro x y he hx hy
    by_cases h : x = y
    · exact .inl h.le
    exact (haway _ _ he hx hy h).imp LT.lt.le LT.lt.le

#print axioms internal_models
end
end KiwiLean.P6b.Exact
