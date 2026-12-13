import KiwiLean.P6c.JoinAttainment
import KiwiLean.P6b.FixedChamber
import KiwiLean.P6b.TwoPartIsolate
import KiwiLean.P6b.TwoPartChain

/-! P6b, the q = 0 star candidates.  Disjoint sums factor at the
order-polynomial level, avoiding any choice of interleaving ranks. -/
namespace KiwiLean.P6b.TwoPart
open KiwiLean.P6a KiwiLean.P6c Finset Filter Topology
open scoped Classical
noncomputable section

section Sum
variable (V W : Type) [Fintype V] [Fintype W] [PartialOrder V] [PartialOrder W]

private theorem comparisons_sum :
    (∑ x : V, ∑ y : V, if x < y then 1 else 0 : ℕ) = comparisons V := by
  rw [← Fintype.sum_prod_type (fun p : V × V ↦ if p.1 < p.2 then 1 else 0),
    sum_boole,Nat.cast_id]
  rfl

theorem disjoint_comparisons :
    comparisons (V ⊕ W) = comparisons V + comparisons W := by
  rw [← comparisons_sum,← comparisons_sum,← comparisons_sum]
  simp only [Fintype.sum_sum_type,Sum.inl_lt_inl_iff,Sum.inr_lt_inr_iff,
    Sum.not_inl_lt_inr,Sum.not_inr_lt_inl,ite_false,sum_const_zero,zero_add,add_zero]

private theorem chain_comparisons (m : ℕ) : comparisons (Fin m) = m.choose 2 := by
  rw [← comparisons_sum,sum_comm]
  calc
    _ = ∑ b : Fin m, b.val := by
      apply sum_congr rfl
      intro b _
      have erow : (∑ a : Fin m, if a < b then 1 else 0 : ℕ) = b.val := by
        have H : univ.filter (fun a ↦ a < b) = Iio b := by ext; simp
        rw [sum_boole,Nat.cast_id,H,Fin.card_Iio]
      refine Eq.trans ?_ erow
      apply sum_congr rfl
      intro a _
      by_cases h : a < b <;> simp [h]
    _ = _ := by
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ i),sum_range_id,Nat.choose_two_right]

variable [DecidableEq V] [DecidableEq W]

theorem disjoint_orders (k : ℕ) :
    (orders (V ⊕ W) k).card = (orders V k).card * (orders W k).card := by
  rw [← card_product]
  refine card_bij (fun f _ ↦ (f ∘ Sum.inl,f ∘ Sum.inr)) ?_ ?_ ?_
  · intro f hf
    obtain ⟨hm,hk⟩ := mem_orders.mp hf
    exact mem_product.mpr ⟨mem_orders.mpr
      ⟨fun _ _ h ↦ hm (Sum.inl_le_inl_iff.mpr h),fun x ↦ hk (.inl x)⟩,
      mem_orders.mpr ⟨fun _ _ h ↦ hm (Sum.inr_le_inr_iff.mpr h),fun x ↦ hk (.inr x)⟩⟩
  · intro f _ g _ he
    funext x
    rcases x with x | x
    · exact congrFun (Prod.mk.inj he).1 x
    · exact congrFun (Prod.mk.inj he).2 x
  · rintro ⟨f,g⟩ h
    obtain ⟨hf,hg⟩ := mem_product.mp h
    obtain ⟨mf,kf⟩ := mem_orders.mp hf
    obtain ⟨mg,kg⟩ := mem_orders.mp hg
    refine ⟨Sum.elim f g,mem_orders.mpr ⟨?_,?_⟩,rfl⟩
    · rintro (a|a) (b|b) hab
      · exact mf (Sum.inl_le_inl_iff.mp hab)
      · exact (Sum.not_inl_le_inr hab).elim
      · exact (Sum.not_inr_le_inl hab).elim
      · exact mg (Sum.inr_le_inr_iff.mp hab)
    · rintro (a|a)
      · exact kf a
      · exact kg a

theorem disjoint_fraction :
    (extensions (V ⊕ W) : ℝ)/(Fintype.card (V ⊕ W)).factorial =
      (extensions V : ℝ)/(Fintype.card V).factorial *
      ((extensions W : ℝ)/(Fintype.card W).factorial) := by
  apply tendsto_nhds_unique (orders_limit (V ⊕ W))
  refine ((orders_limit V).mul (orders_limit W)).congr' (Eventually.of_forall ?_)
  intro k
  change ((orders V k).card : ℝ)/(k:ℝ)^(Fintype.card V) *
    (((orders W k).card : ℝ)/(k:ℝ)^(Fintype.card W)) =
    ((orders (V ⊕ W) k).card : ℝ)/(k:ℝ)^(Fintype.card (V ⊕ W))
  rw [disjoint_orders,Nat.cast_mul,Fintype.card_sum,pow_add,div_mul_div_comm]

end Sum

/-- Adding an incomparable m-chain is exact, with the normalization
expressed as a product so no factorial divisibility lemma is needed. -/
theorem adjoin_chain {j c e : ℕ} (hR : Realizes j c e) (m : ℕ) :
    ∃ E : ℕ, Realizes (m+j) (m.choose 2+c) E ∧
      (E : ℝ)*coreFraction m j = e := by
  obtain ⟨V,_,_,_,hc,hcmp,he⟩ := hR
  refine ⟨extensions (Fin m ⊕ V),⟨Fin m ⊕ V,inferInstance,inferInstance,inferInstance,
    by rw [Fintype.card_sum,Fintype.card_fin,hc],
    by rw [disjoint_comparisons,chain_comparisons,hcmp],rfl⟩,?_⟩
  have H := disjoint_fraction (Fin m) V
  rw [Fintype.card_sum,Fintype.card_fin,hc,Chamber.chain_extensions,Nat.cast_one,he] at H
  rw [coreFraction,← mul_div_assoc,mul_div_right_comm,H]
  field_simp

private theorem choose_two_add (m j : ℕ) :
    m.choose 2+j.choose 2+m*j = (m+j).choose 2 := by
  have H : (m.choose 2 : ℝ)+(j.choose 2 : ℝ)+m*j = ((m+j).choose 2 : ℝ) := by
    rw [Nat.cast_choose_two,Nat.cast_choose_two,Nat.cast_choose_two,Nat.cast_add]
    ring
  exact_mod_cast H

/-- The upper candidate is the complete join with a single oriented
h-star in the j-part. The lower candidate is the disjoint sum of a
chain of size m and a j-chain with h incomparable pairs at its pivot. -/
theorem star_constructors (m : ℕ) {j h : ℕ} (hh : h < j) :
    (∃ e : ℕ, Realizes (m+j) (m*j+h) e ∧ e*(h+1) = m.factorial*j.factorial) ∧
    (∃ c e : ℕ, Realizes (m+j) c e ∧ c + (m*j+h) = (m+j).choose 2 ∧
      (e : ℝ)*coreFraction m j ≤ (h : ℝ)+1) := by
  constructor
  · obtain ⟨O,hc,he⟩ := Join.exact_candidate (Fin (m+j)) m h (by
      rw [Fintype.card_fin]; omega)
    rw [Fintype.card_fin,Nat.add_sub_cancel_left] at hc he
    let _ := O
    refine ⟨@extensions (Fin (m+j)) _ _ O,⟨Fin (m+j),inferInstance,inferInstance,O,
      Fintype.card_fin _,?_,rfl⟩,he⟩
    have hcomp : @comparisons (Fin (m+j)) _ O = @comparisonCount (Fin (m+j)) _ O := by
      rw [comparisonCount,Fintype.card_subtype,comparisons]
    exact hcomp.trans hc
  · obtain ⟨c,e,hR,hc,he⟩ := lower_constructor (j := j-1) (h := h) 0 0 (by omega)
    rw [show 0+(j-1)+(0+1)=j by omega] at hR hc
    rw [zero_mul,zero_add] at hc
    have he' : e ≤ h+1 := by simpa [placements] using he
    obtain ⟨E,hE,hprod⟩ := adjoin_chain hR m
    refine ⟨_,E,hE,?_,?_⟩
    · rw [← choose_two_add]
      omega
    · rw [hprod]
      exact_mod_cast he'

theorem star_candidates (m : ℕ) {j h : ℕ} (hh : h < j) {p : ℝ}
    (hd : (1-p)*((m+j).choose 2 : ℝ) ≤ ((m*j+h : ℕ) : ℝ)) :
    coreFraction m j / ((h : ℝ)+1) ≤ (fPlus (m+j) (1-p) : ℝ)/(m+j).factorial ∧
    (fMinus (m+j) p : ℝ)*coreFraction m j ≤ (h : ℝ)+1 := by
  obtain ⟨⟨e,hR,he⟩,⟨c,E,hS,hc,hE⟩⟩ := star_constructors m hh
  constructor
  · have hmax : e ≤ fPlus (m+j) (1-p) :=
      le_csSup (bounded_extensions _ _) ⟨_,hR,hd⟩
    have he' : (e : ℝ)*(h+1) = (m.factorial : ℝ)*j.factorial := by exact_mod_cast he
    rw [coreFraction,← he',div_right_comm,mul_div_cancel_right₀ _ (by positivity)]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hmax) (by positivity)
  · have H : (c : ℝ) + ((m*j+h : ℕ) : ℝ) = ((m+j).choose 2 : ℝ) := by
      exact_mod_cast hc
    have hmin : fMinus (m+j) p ≤ E := Nat.sInf_le ⟨c,hS,by linarith only [H,hd]⟩
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmin)
      (show 0 ≤ coreFraction m j by unfold coreFraction; positivity)).trans hE

#print axioms disjoint_fraction
#print axioms adjoin_chain
#print axioms star_constructors
#print axioms star_candidates
end
end KiwiLean.P6b.TwoPart
