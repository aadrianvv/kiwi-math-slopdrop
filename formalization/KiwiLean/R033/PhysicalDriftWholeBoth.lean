import KiwiLean.R033.PhysicalDriftWholePrefix
/-! Simultaneous positivity of the original forward polynomial and its
actual reverse, with the same deterministic bound on their genuine
three-piece coefficient word. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set Finset Real

theorem whole_drift_reverse_word (n h j:ℕ)(split:2*h≤n+1)(jn:j≤n)(a b c:ℕ→ℝ):
    wholeDriftWord n h a b c (n-j)=wholeDriftWord n h b a (fun i=>c (n-i)) j:=by
  unfold wholeDriftWord
  rw [show n-(n-j)=j by omega]
  by_cases L:j<h
  · have R:¬n-j<h:=by omega
    simp [L,R]
  · by_cases R:n-j<h
    · simp [L,R]
    · simp [L,R]

theorem whole_drift_middle_reverse (n h:ℕ)(split:2*h≤n+1)(c:ℕ→ℝ):
    wholeMiddleAbs n h (fun i=>c (n-i))=wholeMiddleAbs n h c:=by
  let l:=n+1-2*h
  change (∑i∈range l,|c (n-(h+i))|)=∑i∈range l,|c (h+i)|
  rw [←sum_range_reflect (fun i=>|c (h+i)|) l]
  apply sum_congr rfl
  intro i hi
  have il:=mem_range.mp hi
  congr 2;dsimp only [l];omega

theorem whole_drift_both (n h H:ℕ)(hp:0<h)(Hp:0<H)(split:2*h≤n+1)(Hn:H≤n+1)
    (a b c:ℕ→ℝ){A B μ x:ℝ}(a0:0≤A)(b0:0≤B)(mp:0<μ)
    (ha:∀j,j≤h→|pref a j|≤((H:ℝ)+j)*A)(hb:∀j,j≤h→|pref b j|≤((H:ℝ)+j)*B)
    (bud:2*(A+B)+wholeMiddleAbs n h c/h≤μ/8)
    (lo:exp (-1/(H:ℝ))≤x)(hi:x≤1):
    0<(kac (n+1) (fun j=>μ+wholeDriftWord n h a b c j)).eval x ∧
    0<(kac (n+1) (fun j=>μ+wholeDriftWord n h a b c (n-j))).eval x :=by
  constructor
  · apply physical_drift_prefix Hp Hn _ mp lo hi
    intro j jn
    exact (whole_drift_prefix_control n h H j hp split jn a b c a0 b0 ha hb).trans
      ((mul_le_mul_of_nonneg_left bud (by positivity)).trans_eq (by ring))
  · apply physical_drift_prefix Hp Hn _ mp lo hi
    intro j jn
    have E:pref (fun i=>wholeDriftWord n h a b c (n-i)) j=pref (wholeDriftWord n h b a (fun i=>c (n-i))) j:=by
      unfold pref
      apply sum_congr rfl;intro i hi'
      exact whole_drift_reverse_word n h i split (by have :=mem_range.mp hi';omega) a b c
    rw [E]
    have D:=whole_drift_prefix_control n h H j hp split jn b a (fun i=>c (n-i)) b0 a0 hb ha
    rw [whole_drift_middle_reverse n h split,add_comm B A] at D
    exact D.trans ((mul_le_mul_of_nonneg_left bud (by positivity)).trans_eq (by ring))

#print axioms whole_drift_both
end KiwiLean.R033
