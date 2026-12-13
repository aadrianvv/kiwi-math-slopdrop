import KiwiLean.P6c.StructureCompetitor

/-! No asymptotic construction hypothesis is needed for maximizers. -/
namespace KiwiLean.P6c.Structure
open Finset
noncomputable section

def MaximalAtCount (V : Type) [Fintype V] [DecidableEq V] [PartialOrder V] : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] [PartialOrder W],
    Fintype.card W = Fintype.card V → comparisonCount W = comparisonCount V →
    KiwiLean.P6a.extensions W ≤ KiwiLean.P6a.extensions V

variable {V : Type} [Fintype V] [DecidableEq V] [PartialOrder V]

/-- At most P surplus comparisons over the complete join. -/
theorem MaximalAtCount.lower (hmax : MaximalAtCount V) (r P : ℕ)
    (hn : r+P < Fintype.card V)
    (hm : comparisonCount V ≤ r*(Fintype.card V-r)+P) :
    (Fintype.card V).factorial ≤ (P+1)*(Fintype.card V)^r * KiwiLean.P6a.extensions V := by
  obtain ⟨O,hcount,hE⟩ := competitor (V := V) r (comparisonCount V) (by omega) (by omega)
  have he := @hmax V _ _ O rfl hcount
  exact hE.trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) he)

/-- Choose a bounded integral surplus cap from b and r alone. -/
theorem affine_cap (r : ℕ) (a b : ℚ) (ha : a ≤ (r : ℚ)) :
    ∃ P : ℕ, ∀ n m : ℕ, r ≤ n → (m : ℚ) = a*n+b → m ≤ r*(n-r)+P := by
  obtain ⟨P,hP⟩ := exists_nat_ge (b+(r : ℚ)^2)
  refine ⟨P,?_⟩
  intro n m hn hm
  have ha' := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α := ℚ) n)
  have hp : (m : ℚ) ≤ (r : ℚ)*((n-r : ℕ) : ℚ)+P := by
    rw [Nat.cast_sub hn,hm]
    linarith
  exact_mod_cast hp

/-- At affine comparison counts all sufficiently large maximizers meet
one uniform extension-count lower bound. -/
theorem affine_lower (r : ℕ) (a b : ℚ) (ha : a ≤ (r : ℚ)) :
    ∃ F n₀ : ℕ, 0 < F ∧
      ∀ (W : Type) [Fintype W] [DecidableEq W] [PartialOrder W],
        n₀ ≤ Fintype.card W →
        (comparisonCount W : ℚ) = a*Fintype.card W+b → MaximalAtCount W →
        (Fintype.card W).factorial ≤ F*(Fintype.card W)^r * KiwiLean.P6a.extensions W := by
  obtain ⟨P,hP⟩ := affine_cap r a b ha
  refine ⟨P+1,r+P+1,Nat.succ_pos _,?_⟩
  intro W _ _ _ hn hm hmax
  exact hmax.lower r P (by omega) (hP _ _ (by omega) hm)

/-- The complete "Extracting the large degrees" conclusion for maximizing
posets. No analytic inequalities or external estimates remain as inputs. -/
theorem affine_maximal (r : ℕ) (a b : ℚ) (hr : 0 < r)
    (hlo : (r : ℚ)-1 < a) (hhi : a ≤ (r : ℚ)) :
    ∃ B K n₀ : ℕ, 0 < B ∧ 0 < K ∧
      ∀ (W : Type) [Fintype W] [DecidableEq W] [PartialOrder W],
        n₀ ≤ Fintype.card W →
        (comparisonCount W : ℚ) = a*Fintype.card W+b → MaximalAtCount W →
        ∃ (q : ℕ) (C : Finset W), 0 < q ∧ Fintype.card W ≤ 4*B*q ∧ Core r q K C := by
  obtain ⟨F,M,_,hF⟩ := affine_lower r a b hhi
  obtain ⟨B,K,N,hB,hK,hcore⟩ := affine_structure r F a b hr hlo
  refine ⟨B,K,max M N,hB,hK,?_⟩
  intro W _ _ _ hn hm hmax
  obtain ⟨hmn,hnn⟩ := max_le_iff.mp hn
  exact hcore W hnn hm (hF W hmn hm hmax)

#print axioms affine_lower
#print axioms affine_maximal

/-- The extension count upper bound is now an immediate consequence of
the same disjoint-star inequality. -/
theorem Core.upper {r q K B : ℕ} {C : Finset V} (h : Core r q K C)
    (hn : Fintype.card V ≤ 4*B*q) :
    (Fintype.card V)^r * KiwiLean.P6a.extensions V ≤
      (4*B)^r * (Fintype.card V).factorial := by
  have hh := centers_bound C ∅ q 1 emptyPack (disjoint_empty_right _) (by
    intro x hx
    rw [h.size_eq,card_empty,add_zero]
    exact (Nat.le_add_right _ _).trans (h.large x hx))
  rw [h.size_eq,mul_one] at hh
  calc
    _ ≤ (4*B*(q+1))^r * KiwiLean.P6a.extensions V :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
        (hn.trans (Nat.mul_le_mul_left _ (Nat.le_succ q))) _)
    _ = (4*B)^r * ((q+1)^r * KiwiLean.P6a.extensions V) := by rw [mul_pow,mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ hh

/-- The two-sided order of magnitude of the maximum, stated without
division or real-valued asymptotic notation. -/
theorem affine_growth (r : ℕ) (a b : ℚ) (hr : 0 < r)
    (hlo : (r : ℚ)-1 < a) (hhi : a ≤ (r : ℚ)) :
    ∃ F G n₀ : ℕ, 0 < F ∧ 0 < G ∧
      ∀ (W : Type) [Fintype W] [DecidableEq W] [PartialOrder W],
        n₀ ≤ Fintype.card W →
        (comparisonCount W : ℚ) = a*Fintype.card W+b → MaximalAtCount W →
        (Fintype.card W).factorial ≤ F*(Fintype.card W)^r * KiwiLean.P6a.extensions W ∧
        (Fintype.card W)^r * KiwiLean.P6a.extensions W ≤ G*(Fintype.card W).factorial := by
  obtain ⟨F,M,hF,hlo'⟩ := affine_lower r a b hhi
  obtain ⟨B,K,N,hB,_,hcore⟩ := affine_structure r F a b hr hlo
  refine ⟨F,(4*B)^r,max M N,hF,by positivity,?_⟩
  intro W _ _ _ hn hm hmax
  obtain ⟨hmn,hnn⟩ := max_le_iff.mp hn
  have h := hlo' W hmn hm hmax
  obtain ⟨q,C,_,hq,hC⟩ := hcore W hnn hm h
  exact ⟨h,hC.upper hq⟩

#print axioms affine_growth

end
end KiwiLean.P6c.Structure
