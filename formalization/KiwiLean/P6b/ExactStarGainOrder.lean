import KiwiLean.P6b.ExactMaximumScores

/-! Sharp equality when selecting the two smallest colors and orienting
the repeated endpoints into the smaller color. -/
namespace KiwiLean.P6b.Exact

noncomputable section

theorem starGain_ordered {s t S T d : ℕ} (ht : d ≤ t) (hd : 0 < d)
    (hs : 0 < s) (hTS : T ≤ S) (htT : t ≤ T) (hsS : s ≤ S) :
    starGain S T d ≤ starGain s t d ∧ starGain T S d ≤ starGain s t d ∧
      (starGain S T d = starGain s t d ↔ S = s ∧ T = t) ∧
      (starGain T S d = starGain s t d ↔ S = s ∧ T = t ∧ (d = 1 ∨ T = S)) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  have hdt : (d:ℝ) ≤ t := by exact_mod_cast ht
  have ht' : 0 < (t:ℝ)-d+1 := by linarith
  have h₁ : (s:ℝ) ≤ S := by exact_mod_cast hsS
  have h₂ : (t:ℝ) ≤ T := by exact_mod_cast htT
  have h₃ : (T:ℝ) ≤ S := by exact_mod_cast hTS
  have hT : 0 < (T:ℝ) := by exact_mod_cast (show 0<T by omega)
  have hS : 0 < (S:ℝ) := hs'.trans_le h₁
  have hTd : 0 < (T:ℝ)-d+1 := by linarith
  have hSd : 0 < (S:ℝ)-d+1 := by linarith
  let a := (s:ℝ)*((t:ℝ)-d+1)
  let b := (S:ℝ)*((T:ℝ)-d+1)
  let c := (T:ℝ)*((S:ℝ)-d+1)
  have ha : 0 < a := mul_pos hs' ht'
  have hb : 0 < b := mul_pos hS hTd
  have hc : 0 < c := mul_pos hT hSd
  have hab : a ≤ b := mul_le_mul h₁ (by linarith) ht'.le hS.le
  have htAB : b = a ↔ S = s ∧ T = t := by
    constructor
    · intro he
      constructor
      · by_contra hn
        have hlt : (s:ℝ) < S := by exact_mod_cast (lt_of_le_of_ne hsS (Ne.symm hn))
        have hh : a < b := calc
          _ < (S:ℝ)*((t:ℝ)-d+1) := mul_lt_mul_of_pos_right hlt ht'
          _ ≤ b := mul_le_mul_of_nonneg_left (by linarith) hS.le
        exact hh.ne he.symm
      · by_contra hn
        have hlt : (t:ℝ) < T := by exact_mod_cast (lt_of_le_of_ne htT (Ne.symm hn))
        have hh : a < b := calc
          _ < (s:ℝ)*((T:ℝ)-d+1) := mul_lt_mul_of_pos_left (by linarith) hs'
          _ ≤ b := mul_le_mul_of_nonneg_right h₁ hTd.le
        exact hh.ne he.symm
    · rintro ⟨rfl,rfl⟩
      rfl
  have hdiff : c-b = ((d:ℝ)-1)*((S:ℝ)-T) := by unfold b c; ring
  have hd1 : 0 ≤ (d:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hd)
  have hbc : b ≤ c := sub_nonneg.mp
    (hdiff.symm ▸ mul_nonneg hd1 (sub_nonneg.mpr h₃))
  have hg (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : (d:ℝ)/x = d/y ↔ x = y := by
    rw [div_eq_div_iff hx.ne' hy.ne']
    constructor
    · intro h
      exact (mul_left_cancel₀ hd'.ne' h).symm
    · rintro rfl
      rfl
  change (d:ℝ)/b ≤ d/a ∧ (d:ℝ)/c ≤ d/a ∧
    ((d:ℝ)/b = d/a ↔ S = s ∧ T = t) ∧
    ((d:ℝ)/c = d/a ↔ S = s ∧ T = t ∧ (d = 1 ∨ T = S))
  refine ⟨div_le_div_of_nonneg_left hd'.le ha hab,
    div_le_div_of_nonneg_left hd'.le ha (hab.trans hbc),(hg b a hb ha).trans htAB,?_⟩
  rw [hg c a hc ha]
  constructor
  · intro h
    have e₁ : b = a := le_antisymm (h ▸ hbc) hab
    obtain ⟨hS',hT'⟩ := htAB.mp e₁
    have e₂ := hdiff
    rw [h,e₁,sub_self] at e₂
    exact ⟨hS',hT',(mul_eq_zero.mp e₂.symm).imp
      (fun h ↦ by exact_mod_cast sub_eq_zero.mp h)
      (fun h ↦ by exact_mod_cast (sub_eq_zero.mp h).symm)⟩
  · rintro ⟨hs₀,ht₀,hzero⟩
    have he : b = a := htAB.mpr ⟨hs₀,ht₀⟩
    have hz : ((d:ℝ)-1)*((S:ℝ)-T) = 0 := by
      rcases hzero with rfl | rfl <;> simp
    rw [hz,he] at hdiff
    exact sub_eq_zero.mp hdiff

#print axioms starGain_ordered

end
end KiwiLean.P6b.Exact
