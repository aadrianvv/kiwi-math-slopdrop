import KiwiLean.P5d.SmoothLocal

/-! Freezing the paired letters at all other nodes leaves an affine
experiment. All ancestors depend just on the chosen node's total;
only the fresh detail also depends on its signed difference. -/
namespace KiwiLean.P5d.Hybrid
open MeasureTheory Finset KiwiLean.P5d.Haar
noncomputable section

variable {m d k : ℕ}

def collect (w : Row m (VPair d)) : Coeff (m+1) d :=
  merge (raw d m (fun j ↦ (w j).1)) (fun j ↦ (w j).2)

def expose (w : Row m (VPair d)) (i : Idx m) (p : VPair d) :=
  collect (Function.update w i p)

theorem collect_measurable (d m : ℕ) : Measurable (collect (m := m) (d := d)) :=
  (merge_measurable _ m).comp
    (((raw_measurable d m).comp (measurable_pi_iff.mpr (fun i ↦
      (measurable_pi_apply i).fst))).prodMk
      (measurable_pi_iff.mpr (fun i ↦ (measurable_pi_apply i).snd)))

theorem expose_measurable (w : Row m (VPair d)) (i : Idx m) :
    Measurable (expose w i) :=
  (collect_measurable d m).comp (measurable_update'.comp
    (measurable_const.prodMk measurable_id))

theorem expose_avoid (w : Row m (VPair d)) (i : Idx m) {p q : VPair d} (he : p.1 = q.1) :
    Avoid (odd i) (expose w i p) (expose w i q) := by
  have ht : (fun j ↦ (Function.update w i p j).1) = fun j ↦ (Function.update w i q j).1 := by
    funext j
    by_cases hj : j = i
    · simp [hj,he]
    · simp [Function.update_of_ne hj]
  intro j hj
  unfold expose collect
  rw [ht]
  rcases parity j with hh|hh
  · rw [hh,merge_even,merge_even]
  · have hn : parent j ≠ i := fun hz ↦ hj (hh.trans (congrArg odd hz))
    rw [hh,merge_odd,merge_odd]
    simp only [Function.update_of_ne hn]

theorem expose_feed (w : Row m (VPair d)) (i : Idx m) (hm : m ≤ k)
    (t : VectorD d → VPair d) (η : ℝ) (hη : |η| ≤ 1)
    (h₁ : ∀ x, (t x).1 = (t 0).1 + x)
    (h₂ : ∀ x, (t x).2 = (t 0).2 + η • x) :
    Feed k (fun x ↦ expose w i (t x)) := by
  obtain ⟨a,ha,hs,h⟩ := pulse d i
  let b (l : Idx m) := if l = i then η else 0
  let S := insert (odd i) ((support i).image even)
  refine ⟨merge a b,⟨S,?_,?_⟩,?_,?_⟩
  · exact (card_insert_le _ _).trans ((Nat.succ_le_succ (card_image_le.trans (support_size i))).trans
      (by omega))
  · intro j hj
    rcases parity j with he|he
    · rw [he] at hj ⊢
      rw [merge_even]
      exact hs _ (fun ht ↦ hj (mem_insert_of_mem (mem_image_of_mem even ht)))
    · have hh : parent j ≠ i := fun hh ↦ hj (by rw [he,hh]; exact mem_insert_self _ _)
      rw [he,merge_odd]
      exact ite_eq_right hh
  · intro j
    rcases parity j with he|he
    · rw [he,merge_even]
      exact ha _
    · rw [he,merge_odd]
      unfold b
      split_ifs
      · exact hη
      · norm_num
  · intro x j
    let U (v : VectorD d) (l : Idx m) := (Function.update w i (t v) l).1
    have hu : Avoid i (U x) (U 0) := by
      intro l hl
      simp only [U,Function.update_of_ne hl]
    have heq : U x i - U 0 i = x := by
      simp only [U,Function.update_self]
      rw [h₁ x]
      abel
    dsimp only [expose,collect]
    rcases parity j with he|he
    · rw [he,merge_even,merge_even,merge_even]
      exact (h (U x) (U 0) hu _).trans (by rw [heq])
    · rw [he,merge_odd,merge_odd,merge_odd]
      by_cases hj : parent j = i
      · simp only [hj,b,ite_eq_left rfl,Function.update_self]
        exact h₂ x
      · simp only [b,ite_eq_right hj,Function.update_of_ne hj,zero_smul,add_zero]

theorem expose_node (w : Row m (VPair d)) (i : Idx m) (hm : m ≤ k) :
    Node k (expose w i) := by
  refine ⟨expose_measurable w i,?_,?_,?_⟩
  · intro y
    apply expose_feed w i hm (fun x ↦ both (x,y)) 1 (by norm_num)
    · intro x; simp [both,add_comm]
    · intro x; simp [both,sub_eq_add_neg,add_comm]
  · intro x
    apply expose_feed w i hm (fun y ↦ both (x,y)) (-1) (by norm_num)
    · intro y; simp [both]
    · intro y; simp [both,sub_eq_add_neg]
  · intro y
    apply expose_feed w i hm (fun x ↦ (x,y)) 0 (by norm_num)
    · intro x; simp
    · intro x; simp

#print axioms expose_node
#print axioms expose_avoid
end
end KiwiLean.P5d.Hybrid
