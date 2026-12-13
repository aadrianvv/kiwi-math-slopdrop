import KiwiLean.P6b.ExactInterleavings
import KiwiLean.P6b.ExactBaseLayers
import KiwiLean.P6b.ColorSlots

/-! All interleavings of disjoint components versus their ordinal sum.
The internal orders are arbitrary and are not assumed to be chains. -/
namespace KiwiLean.P6b.Exact
open KiwiLean.P6a Finset
open scoped Classical
noncomputable section

variable {V I : Type}

@[instance_reducible]
def parallelOrder (P : PartialOrder V) (c : V → I) : PartialOrder V :=
  let R (x y : V) := c x = c y ∧ P.lt x y
  let _ : IsStrictOrder V R :=
    { irrefl := by
        let _ := P
        exact fun x h ↦ lt_irrefl x h.2
      trans := by
        let _ := P
        exact fun _ _ _ h g ↦ ⟨h.1.trans g.1,lt_trans h.2 g.2⟩ }
  partialOrderOfSO R

@[instance_reducible]
def stackOrder (P : PartialOrder V) (c : V → I) (r : I → ℕ) : PartialOrder V :=
  let R (x y : V) := (c x = c y ∧ P.lt x y) ∨ r (c x) < r (c y)
  let _ : IsStrictOrder V R :=
    { irrefl := by
        let _ := P
        exact fun x h ↦ h.elim (fun h ↦ lt_irrefl x h.2) (lt_irrefl _)
      trans := by
        let _ := P
        rintro x y z (⟨he,h⟩|h) (⟨he',g⟩|g)
        · exact .inl ⟨he.trans he',lt_trans h g⟩
        · exact .inr (by rwa [he])
        · exact .inr (by rwa [← he'])
        · exact .inr (h.trans g) }
  partialOrderOfSO R

@[instance_reducible]
private def plainOrder (c : V → I) (r : I → ℕ) : PartialOrder V :=
  let R (x y : V) := r (c x) < r (c y)
  let _ : IsStrictOrder V R :=
    { irrefl := fun _ ↦ lt_irrefl _
      trans := fun _ _ _ h g ↦ lt_trans h g }
  partialOrderOfSO R

variable [Fintype V] [Fintype I] [LinearOrder I] {m : I → ℕ}

private def legalWords (P : PartialOrder V) (e : Blocks m ≃ V) (σ : Within m) :
    Finset (Interleaving m (Fintype.card V)) :=
  let _ := P
  interleavings e σ

private theorem legal_iff (P : PartialOrder V) (e : Blocks m ≃ V) (σ : Within m)
    (w : Interleaving m (Fintype.card V)) :
    w ∈ legalWords P e σ ↔ ∀ x y, P.lt (e (assign σ x)) (e (assign σ y)) →
      sorted w.property x < sorted w.property y := by
  let _ := P
  exact mem_interleavings

private theorem parallel_all (P : PartialOrder V) (c : V → I) (e : Blocks m ≃ V)
    (hc : ∀ (σ : Within m) x, c (e (assign σ x)) = x.1)
    (hP : ∀ x y, P.lt x y → c x = c y)
    (σ : Within m) (h : (legalWords P e σ).Nonempty) : legalWords P e σ = univ := by
  obtain ⟨w,hw⟩ := h
  have H := (legal_iff P e σ w).mp hw
  refine eq_univ_of_forall fun u ↦ (legal_iff P e σ u).mpr ?_
  rintro ⟨i,x⟩ ⟨j,y⟩ hxy
  have hij := hP _ _ hxy
  rw [hc,hc] at hij
  change i = j at hij
  subst j
  exact sorted_strict u.property i ((sorted_strict w.property i).lt_iff_lt.mp (H _ _ hxy))

variable [DecidableEq V]

private theorem extensions_legal (P : PartialOrder V) (e : Blocks m ≃ V) :
    @extensions V _ _ P = ∑ σ : Within m, (legalWords P e σ).card := by
  let _ := P
  exact extensions_interleavings e

variable [Nonempty I]

omit [DecidableEq V] in
private theorem plain_singleton (c : V → I) (r : I → ℕ) (hr : Function.Injective r)
    (hs : ∀ i, 0 < sizes c i) (e : Blocks (sizes c) ≃ V)
    (hc : ∀ (σ : Within (sizes c)) x, c (e (assign σ x)) = x.1)
    (σ : Within (sizes c)) : (legalWords (plainOrder c r) e σ).card = 1 := by
  let _ := plainOrder c r
  have he (x y) : (compGraph V).Adj x y ↔ c x ≠ c y := by
    change (r (c x) < r (c y) ∨ r (c y) < r (c x)) ↔ c x ≠ c y
    rw [← ne_iff_lt_or_gt,hr.ne_iff]
  have h := (base_maximum c hs ((internal_zero _ _).mpr fun x y ↦ (he x y).mp)
    ((missing_zero _ _).mpr fun x y ↦ (he x y).mpr)).2
  have hcard : Fintype.card (Within (sizes c)) = ∏ i, (sizes c i).factorial := by
    unfold Within
    rw [Fintype.card_pi]
    exact prod_congr rfl fun _ _ ↦ by rw [Fintype.card_perm,Fintype.card_fin]
  have same (τ : Within (sizes c)) :
      legalWords (plainOrder c r) e τ = legalWords (plainOrder c r) e σ := by
    ext w
    rw [legal_iff,legal_iff]
    change (∀ x y, r (c (e (assign τ x))) < r (c (e (assign τ y))) →
        sorted w.property x < sorted w.property y) ↔
      (∀ x y, r (c (e (assign σ x))) < r (c (e (assign σ y))) →
        sorted w.property x < sorted w.property y)
    simp only [hc]
  rw [extensions_legal _ e,← hcard] at h
  conv_lhs at h => arg 2; ext τ; rw [same τ]
  rw [sum_const,card_univ,smul_eq_mul] at h
  exact Nat.eq_of_mul_eq_mul_left Fintype.card_pos (h.trans (mul_one _).symm)

/-- Adding every cross comparison in a fixed order of the classes
multiplies the count by the product of factorials divided by n!. -/
theorem stack_transfer (c : V → I) (r : I → ℕ) (hr : Function.Injective r)
    (hs : ∀ i, 0 < sizes c i) (P Q : PartialOrder V)
    (hP : ∀ x y, P.lt x y → c x = c y)
    (hQ : ∀ x y, Q.lt x y ↔ P.lt x y ∨ r (c x) < r (c y)) :
    @extensions V _ _ P * (∏ i, (sizes c i).factorial) =
      @extensions V _ _ Q * (Fintype.card V).factorial := by
  let e : Blocks (sizes c) ≃ V := colorSlots c
  have hc : ∀ (σ : Within (sizes c)) x, c (e (assign σ x)) = x.1 := by
    rintro σ ⟨i,x⟩
    exact colorSlots_color c i (σ i x)
  have he (σ : Within (sizes c)) :
      legalWords Q e σ = legalWords P e σ ∩ legalWords (plainOrder c r) e σ := by
    ext w
    rw [mem_inter,legal_iff,legal_iff,legal_iff]
    constructor
    · intro h
      exact ⟨fun x y h' ↦ h x y ((hQ _ _).mpr (.inl h')),
        fun x y h' ↦ h x y ((hQ _ _).mpr (.inr h'))⟩
    · rintro ⟨h,g⟩ x y h'
      exact ((hQ _ _).mp h').elim (h x y) (g x y)
  rw [extensions_legal _ e,extensions_legal _ e,sum_mul,sum_mul]
  refine sum_congr rfl fun σ _ ↦ ?_
  rw [he σ]
  by_cases h : (legalWords P e σ).Nonempty
  · rw [parallel_all P c e hc hP σ h,univ_inter,plain_singleton c r hr hs e hc σ,one_mul,
      card_univ,Fintype.card_coe]
    have h' := words_factorial (e.trans (Fintype.equivFin V))
    rwa [Fintype.card_fin] at h'
  · rw [not_nonempty_iff_eq_empty.mp h,empty_inter,card_empty,zero_mul,zero_mul]

#print axioms stack_transfer
end
end KiwiLean.P6b.Exact
