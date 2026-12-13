import KiwiLean.P5d.RawHaar

/-! A hidden child total appears, with coefficient of magnitude at
most one, in at most one observation per ancestral level. -/
namespace KiwiLean.P5d.Hybrid
open Finset KiwiLean.P5d.Haar
noncomputable section

variable {d m : ℕ}

theorem even_inj : Function.Injective (even (m := m)) := by
  intro i j h
  have he : 2*i.val = 2*j.val := congrArg Fin.val h
  exact Fin.ext (by omega)

theorem odd_inj : Function.Injective (odd (m := m)) := by
  intro i j h
  have he : 2*i.val+1 = 2*j.val+1 := congrArg Fin.val h
  exact Fin.ext (by omega)

theorem even_ne_odd (i j : Idx m) : even i ≠ odd j := by
  intro h
  have he : 2*i.val = 2*j.val+1 := congrArg Fin.val h
  omega

def Avoid {A E : Type} (i : A) (x y : A → E) := ∀ j, j ≠ i → x j = y j

theorem pulse_pair (d : ℕ) (i : Idx (m+1)) :
    ∃ η : ℝ, |η| ≤ 1 ∧ ∀ x y : Row (m+1) (VectorD d), Avoid i x y →
      Avoid (parent i) (total x) (total y) ∧
      total x (parent i) - total y (parent i) = x i - y i ∧
      Avoid (parent i) (detail x) (detail y) ∧
      detail x (parent i) - detail y (parent i) = η • (x i - y i) := by
  let j := parent i
  have hp : i = even j ∨ i = odd j := parity i
  have hh (x y : Row (m+1) (VectorD d)) (h : Avoid i x y) (l : Idx m) (hl : l ≠ j) :
      x (even l) = y (even l) ∧ x (odd l) = y (odd l) := by
    refine ⟨h _ ?_,h _ ?_⟩
    · rcases hp with he|he
      · exact fun hz ↦ hl (even_inj (hz.trans he))
      · exact fun hz ↦ even_ne_odd _ _ (hz.trans he)
    · rcases hp with he|he
      · exact fun hz ↦ even_ne_odd _ _ (hz.trans he).symm
      · exact fun hz ↦ hl (odd_inj (hz.trans he))
  have ht (x y : Row (m+1) (VectorD d)) (h : Avoid i x y) : Avoid j (total x) (total y) :=
    fun l hl ↦ congrArg₂ (· + ·) (hh x y h l hl).1 (hh x y h l hl).2
  have hd (x y : Row (m+1) (VectorD d)) (h : Avoid i x y) : Avoid j (detail x) (detail y) :=
    fun l hl ↦ congrArg₂ (· - ·) (hh x y h l hl).1 (hh x y h l hl).2
  rcases hp with he|he
  · refine ⟨1,by norm_num,fun x y h ↦ ⟨ht x y h,?_,hd x y h,?_⟩⟩
    · have hw := h (odd j) (fun hz ↦ even_ne_odd _ _ (hz.trans he).symm)
      change x (even j) + x (odd j) - (y (even j) + y (odd j)) = x i - y i
      rw [hw,he]
      abel
    · have hw := h (odd j) (fun hz ↦ even_ne_odd _ _ (hz.trans he).symm)
      change x (even j) - x (odd j) - (y (even j) - y (odd j)) = (1:ℝ) • (x i - y i)
      rw [hw,he,one_smul]
      abel
  · refine ⟨-1,by norm_num,fun x y h ↦ ⟨ht x y h,?_,hd x y h,?_⟩⟩
    · have hw := h (even j) (fun hz ↦ even_ne_odd _ _ (hz.trans he))
      change x (even j) + x (odd j) - (y (even j) + y (odd j)) = x i - y i
      rw [hw,he]
      abel
    · have hw := h (even j) (fun hz ↦ even_ne_odd _ _ (hz.trans he))
      change x (even j) - x (odd j) - (y (even j) - y (odd j)) = (-1:ℝ) • (x i - y i)
      rw [hw,he,neg_one_smul]
      abel

theorem pulse (d : ℕ) (i : Idx m) :
    ∃ a : Row m ℝ, (∀ j, |a j| ≤ 1) ∧ (∀ j ∉ support i, a j = 0) ∧
      ∀ x y : Row m (VectorD d), Avoid i x y →
        ∀ j, raw d m x j = raw d m y j + a j • (x i - y i) := by
  induction m with
  | zero =>
    refine ⟨fun _ ↦ 1,by simp,by simp [support],?_⟩
    intro x y _ j
    have he : j = i := by
      apply Fin.ext
      have hj : j.val < 1 := j.isLt
      have hi : i.val < 1 := i.isLt
      omega
    simp only [he,raw,id_eq,one_smul]
    abel
  | succ m ih =>
    obtain ⟨a,ha,hs,h⟩ := ih (parent i)
    obtain ⟨η,hη,hp⟩ := pulse_pair d i
    let b (l : Idx m) := if l = parent i then η else 0
    refine ⟨merge a b,?_,?_,?_⟩
    · intro j
      rcases parity j with he|he
      · rw [he,merge_even]
        exact ha _
      · rw [he,merge_odd]
        unfold b
        split_ifs
        · exact hη
        · norm_num
    · intro j hj
      rw [support] at hj
      rcases parity j with he|he
      · rw [he,merge_even]
        rw [he] at hj
        exact hs _ (fun ht ↦ hj (mem_insert_of_mem (mem_image_of_mem even ht)))
      · rw [he,merge_odd]
        rw [he] at hj
        have hn : parent j ≠ parent i := by
          intro hz
          rw [hz] at hj
          exact hj (mem_insert_self _ _)
        exact ite_eq_right hn
    · intro x y hxy j
      obtain ⟨hc,he,hf,hg⟩ := hp x y hxy
      rcases parity j with hj|hj
      · rw [hj,raw_apply x,raw_apply y,merge_even,merge_even,merge_even,h _ _ hc,he]
      · rw [hj,raw_apply x,raw_apply y,merge_odd,merge_odd,merge_odd]
        by_cases ht : parent j = parent i
        · rw [ht,show b (parent i) = η from ite_eq_left rfl,← hg]
          abel
        · rw [show b (parent j) = 0 from ite_eq_right ht,zero_smul,add_zero]
          exact hf _ ht

#print axioms pulse
end
end KiwiLean.P5d.Hybrid
