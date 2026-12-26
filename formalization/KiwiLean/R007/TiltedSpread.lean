import KiwiLean.R007.TiltedPrices

/-! # The single-site spread bound in the presence of arbitrary weights -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Pressure
open Filter Finset Real SideCLT
open scoped Classical

private theorem ignores_spread {i : ℕ} {F : DurfeeCode → ℝ} (h : Ignores i F)
    (u : DurfeeCode) (s t : ℕ) : F (spread i s t u) = F u := by
  by_cases hi : i < u.d
  · rw [spread,dite_eq_left hi]
    refine h _ _ ?_ ?_
    · rfl
    intro j hj
    by_cases hj' : j < u.d
    · have hne : (⟨j,hj'⟩ : Fin u.d) ≠ ⟨i,hi⟩ := fun e => hj (congrArg Fin.val e)
      simp [contrastAt,countX,flip,hj',inc,hne]
    simp [contrastAt,countX,flip,hj']
  simp [spread,hi]

def narrow (M : ℝ) (J i : ℕ) (u : DurfeeCode) :=
  i < u.d ∧ (J:ℝ)*|signal M i u| < 1

theorem weighted_spread {M P : ℝ} {F : DurfeeCode → ℝ} (h : Paid M P F)
    {i : ℕ} (hf : Ignores i F) (n : ℕ) {J : ℕ} (hj : 0 < J) (hi : (J:ℝ)*(i+1) ≤ M) :
    (J:ℝ) * (∑ u : atArea n, F u.val * yes (narrow M J i u.val)) ≤
      P * exp (n/M) * exp 2 := by
  rw [subcharge]
  have hm := h.mp
  let A := {u : atArea n // narrow M J i u.val}
  let x := M / ((J:ℝ)*(i+1))
  let t := ⌈x⌉₊
  let R := J*t
  have hx : 0 < (J:ℝ)*(i+1) := by positivity
  have ht (u : A) : |contrastAt i u.val.val| < (t:ℤ) := by
    have hu := u.property.2
    rw [signal_val,abs_div,abs_of_pos hm,abs_mul,abs_of_pos (by positivity : 0 < (i:ℝ)+1),
      ← mul_div_assoc,div_lt_iff₀ hm,one_mul,← mul_assoc,mul_comm] at hu
    have h' := (lt_div_iff₀ hx).mpr hu |>.trans_le (Nat.le_ceil x)
    exact_mod_cast h'
  have hl : (((i+1)*R:ℕ):ℝ) ≤ 2*M := by
    have ht' := Nat.ceil_lt_add_one (le_of_lt (by unfold x; positivity : 0 < x))
    have he := mul_le_mul_of_nonneg_right ht'.le hx.le
    rw [add_mul,one_mul,show x * ((J:ℝ)*(i+1)) = M from div_mul_cancel₀ _ hx.ne'] at he
    unfold R t
    push_cast
    nlinarith only [he,hi]
  let f : A × Fin J → atArea (n+(i+1)*R) := fun z =>
    ⟨spread i (R-z.2.val*t) (z.2.val*t) z.1.val.val,by
      have hz := Nat.mul_le_mul_right t z.2.isLt.le
      change (spread i (R-z.2.val*t) (z.2.val*t) z.1.val.val).area = _
      rw [show (spread _ _ _ _).area = _ from (spread_facts z.1.property.1 _ _).1,
        Nat.sub_add_cancel hz,show z.1.val.val.area = n from z.1.val.property]⟩
  have inj : Function.Injective f := by
    rintro ⟨u,b⟩ ⟨v,c⟩ he
    have h' := congrArg (fun z : atArea (n+(i+1)*R) => contrastAt i z.val) he
    dsimp only [f] at h'
    rw [(spread_facts u.property.1 _ _).2.1,(spread_facts v.property.1 _ _).2.1,
      Nat.cast_sub (Nat.mul_le_mul_right t b.isLt.le),
      Nat.cast_sub (Nat.mul_le_mul_right t c.isLt.le)] at h'
    have hbc : b = c := by
      have h₁ := abs_lt.mp (ht u)
      have h₂ := abs_lt.mp (ht v)
      rcases lt_trichotomy b.val c.val with hlt|heq|hlt
      · have hlt' := Nat.mul_le_mul_right t hlt
        rw [Nat.succ_mul] at hlt'
        omega
      · exact Fin.ext heq
      · have hlt' := Nat.mul_le_mul_right t hlt
        rw [Nat.succ_mul] at hlt'
        omega
    subst c
    have hh := congrArg (fun z : atArea (n+(i+1)*R) =>
      undoSpread i (R-b.val*t) (b.val*t) z.val) he
    dsimp only [f] at hh
    rw [(spread_facts u.property.1 _ _).2.2,(spread_facts v.property.1 _ _).2.2] at hh
    exact Prod.ext (Subtype.ext (Subtype.ext hh)) rfl

  have hu := transfer h f inj
  rw [Fintype.sum_prod_type] at hu
  simp only [f,ignores_spread hf,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum] at hu
  apply hu.trans
  rw [mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_left _ h.pp
  rw [exp_le_exp,Nat.cast_add,add_div]
  exact add_le_add le_rfl ((div_le_iff₀ hm).mpr hl)

#print axioms weighted_spread
end KiwiLean.R007.Switch.Pressure
