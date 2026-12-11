import KiwiLean.ClumsyPacking.AuditA4Weighted

namespace KiwiLean.AuditA4
open scoped BigOperators
noncomputable section

variable {ι : Type*} [Fintype ι]

theorem weighted_const (w : ι → ℝ) (c : ℝ) :
    weighted w (fun _ => c)=(weighted w (fun _ => 1))*c := by
  simpa only [one_mul,mul_comm c] using weighted_const_mul w (fun _ => 1) c

theorem scalar_forest_implies_all_full {k : ℕ} (hk : 2≤k)
    (w : ι → ℝ) (a h v : ι → ℕ) (hw : ∀ i, 0≤w i)
    (hA : ∀ i, a i≤k) (hTree : ∀ i, h i+v i+1=a i)
    (hP : 0<weighted w (fun _ => 1))
    (hTest : ∀ i, 1≤weighted w (fun j => a j)*a i -
       weighted w (fun j => h j)*h i - weighted w (fun j => v j)*v i)
    (hSmall : weighted w (fun j => a j) * evenRate k < 1) :
    (∀ i, a i=k) ∧ |(weighted w (fun j => h j)-weighted w (fun j => v j))/
      weighted w (fun _ => 1)|<1 := by
  let P := weighted w (fun _ => 1)
  let d := weighted w (fun j => a j)
  let H := weighted w (fun j => h j)
  let V := weighted w (fun j => v j)
  have hd : P≤d := weighted_mono w hw (fun i => by have J := hTree i; exact_mod_cast (show 1≤a i by omega))
  have hd0 : 0<d := hP.trans_le hd
  have Hsum : H+V=d-P := weighted_tree_identity w _ _ _
    (fun i => by exact (eq_sub_iff_add_eq.mpr (by exact_mod_cast hTree i)))
  have hsk : d/P≤k := by
    refine (div_le_iff₀ hP).mpr ?_
    have H := weighted_mono w hw (fun i => show (a i:ℝ)≤k by exact_mod_cast hA i)
    change d≤(k:ℝ)*P
    rw [mul_comm (k:ℝ),←weighted_const]
    exact H
  have hForest := normalize_forest_budget hP hd0 Hsum (weighted_forest_bound w _ _ _ hw hTest)
  have hb := even_forces_large_balanced (show (2:ℝ)≤k by exact_mod_cast hk)
    (div_pos hd0 hP) hsk hd0.le hSmall hForest
  refine ⟨?_,hb.2⟩
  intro i
  by_contra hn
  have hAi : (a i:ℝ)≤(k:ℝ)-1 := by
    have Hk : a i+1≤k := by have H := hA i; omega
    exact le_sub_iff_add_le.mpr (by exact_mod_cast Hk)
  have hT : (h i:ℝ)+v i=(a i:ℝ)-1 := eq_sub_iff_add_eq.mpr (by exact_mod_cast hTree i)
  have hU : |(h i:ℝ)-v i|≤(a i:ℝ)-1 := abs_le.mpr
    ⟨by linarith [Nat.cast_nonneg (α:=ℝ) (h i)],by linarith [Nat.cast_nonneg (α:=ℝ) (v i)]⟩
  apply smaller_test_impossible (show (2:ℝ)≤k by exact_mod_cast hk) hb.1 hd0.le hAi hb.2 hU hSmall
  rw [←normalize_small_test hP hd0 Hsum hT]
  exact hTest i

theorem even_select_direction [Nonempty ι] {k : ℕ} (hk : Even k)
    (w : ι → ℝ) (h v : ι → ℕ) (hw : ∀ i, 0≤w i)
    (hTree : ∀ i, h i+v i+1=k) (hP : 0<weighted w (fun _ => 1)) :
    ∃ b : Bool, ∃ i : ι, 1≤(if b then h i else v i : ℝ)-(if b then v i else h i : ℝ) ∧
      weighted w (fun j => if b then v j else h j)≤weighted w (fun j => if b then h j else v j) := by
  classical
  have hne (i : ι) : h i≠v i := by
    obtain ⟨m,hm⟩ := hk
    have H := hTree i
    omega
  have sel (p q : ι → ℕ) (H : weighted w (fun i => q i)≤weighted w (fun i => p i))
      (HN : ∀ i, p i≠q i) : ∃ i, 1≤(p i:ℝ)-q i := by
    by_contra! h
    have hlt (i : ι) : p i+1≤q i := by
      have hh := h i
      have HN' := HN i
      by_contra! ht
      have Ht : q i+1≤p i := by omega
      have HH : (q i:ℝ)+1≤p i := by exact_mod_cast Ht
      linarith
    have Hw := weighted_mono w hw (fun i => show (p i:ℝ)+1≤q i by exact_mod_cast hlt i)
    rw [weighted_add] at Hw
    linarith
  by_cases hh : weighted w (fun i => v i)≤weighted w (fun i => h i)
  · obtain ⟨i,hi⟩ := sel h v hh hne
    exact ⟨true,i,hi,hh⟩
  · have H : weighted w (fun i => h i)≤weighted w (fun i => v i) := le_of_lt (lt_of_not_ge hh)
    obtain ⟨i,hi⟩ := sel v h H (fun j => (hne j).symm)
    exact ⟨false,i,hi,H⟩

#print axioms scalar_forest_implies_all_full
#print axioms even_select_direction
end
end KiwiLean.AuditA4
