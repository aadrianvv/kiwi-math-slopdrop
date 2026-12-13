import KiwiLean.P5d.HaarSupport

/-! Unnormalized Haar packets. The constant and detail inputs are
literal sums and differences; reconstruction takes averages. This
normalization is important when pricing absolute errors in the rows. -/
namespace KiwiLean.P5d.Hybrid
open MeasureTheory Finset KiwiLean.P5d.Haar
noncomputable section

variable {d m : ℕ} {E : Type} [MeasurableSpace E]

def merge (x y : Row m E) : Row (m+1) E := (split m E).symm (x,y)

@[simp] theorem merge_even (x y : Row m E) (i : Idx m) :
    merge x y (even i) = x i := join_even (x,y) i

@[simp] theorem merge_odd (x y : Row m E) (i : Idx m) :
    merge x y (odd i) = y i := join_odd (x,y) i

def total (x : Row (m+1) (VectorD d)) : Row m (VectorD d) :=
  fun i ↦ x (even i) + x (odd i)

def detail (x : Row (m+1) (VectorD d)) : Row m (VectorD d) :=
  fun i ↦ x (even i) - x (odd i)

def raw (d : ℕ) : ∀ m : ℕ, Row m (VectorD d) → Row m (VectorD d)
  | 0 => id
  | m+1 => fun x ↦ merge (raw d m (total x)) (detail x)

theorem raw_apply (x : Row (m+1) (VectorD d)) :
    raw d (m+1) x = merge (raw d m (total x)) (detail x) := rfl

def reconstruct (d : ℕ) : ∀ m : ℕ, Row m (VectorD d) → Row m (VectorD d)
  | 0 => id
  | m+1 => fun x ↦
    let y := reconstruct d m (fun j ↦ x (even j))
    merge (fun j ↦ (1/2:ℝ) • (y j + x (odd j)))
      (fun j ↦ (1/2:ℝ) • (y j - x (odd j)))

theorem merge_measurable (E : Type) [MeasurableSpace E] (m : ℕ) :
    Measurable (fun z : Row m E × Row m E ↦ merge z.1 z.2) :=
  (split m E).symm.measurable

theorem raw_measurable (d m : ℕ) : Measurable (raw d m) := by
  induction m with
  | zero => exact measurable_id
  | succ m ih =>
    have hu : Measurable (total (d := d) (m := m)) := measurable_pi_iff.mpr
      (fun i ↦ (measurable_pi_apply (even i)).add (measurable_pi_apply (odd i)))
    have hv : Measurable (detail (d := d) (m := m)) := measurable_pi_iff.mpr
      (fun i ↦ (measurable_pi_apply (even i)).sub (measurable_pi_apply (odd i)))
    exact (merge_measurable _ m).comp ((ih.comp hu).prodMk hv)

theorem reconstruct_measurable (d m : ℕ) : Measurable (reconstruct d m) := by
  induction m with
  | zero => exact measurable_id
  | succ m ih =>
    have hu : Measurable (fun x : Row (m+1) (VectorD d) ↦
        reconstruct d m (fun j ↦ x (even j))) :=
      ih.comp (measurable_pi_iff.mpr (fun j ↦ measurable_pi_apply (even j)))
    have hv (j : Idx m) : Measurable (fun x : Row (m+1) (VectorD d) ↦ x (odd j)) :=
      measurable_pi_apply _
    exact (merge_measurable _ m).comp
      ((measurable_pi_iff.mpr (fun j ↦ (((measurable_pi_apply j).comp hu).add
        (hv j)).const_smul (1/2:ℝ))).prodMk
       (measurable_pi_iff.mpr (fun j ↦ (((measurable_pi_apply j).comp hu).sub
        (hv j)).const_smul (1/2:ℝ))))

theorem reconstruct_even (x : Row (m+1) (VectorD d)) (i : Idx m) :
    reconstruct d (m+1) x (even i) =
      (1/2:ℝ) • (reconstruct d m (fun j ↦ x (even j)) i + x (odd i)) := by
  rw [reconstruct]
  exact merge_even _ _ i

theorem reconstruct_odd (x : Row (m+1) (VectorD d)) (i : Idx m) :
    reconstruct d (m+1) x (odd i) =
      (1/2:ℝ) • (reconstruct d m (fun j ↦ x (even j)) i - x (odd i)) := by
  rw [reconstruct]
  exact merge_odd _ _ i

theorem reconstruct_raw (x : Row m (VectorD d)) :
    reconstruct d m (raw d m x) = x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have he : (fun j ↦ raw d (m+1) x (even j)) = raw d m (total x) := by
      funext j
      rw [raw_apply,merge_even]
    funext i r
    rcases parity i with h|h
    · rw [h,reconstruct_even,he,ih,raw_apply,merge_odd]
      simp only [total,detail,Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.sub_apply]
      ring
    · rw [h,reconstruct_odd,he,ih,raw_apply,merge_odd]
      simp only [total,detail,Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.sub_apply]
      ring

def position (w : Row m (VectorD d)) : ℕ → VectorD d :=
  walk (extendWord (reconstruct d m w))

theorem position_raw (x : Row m (VectorD d)) :
    position (raw d m x) = walk (extendWord x) := by rw [position,reconstruct_raw]

theorem position_succ (w : Row m (VectorD d)) {i : ℕ} (hi : i < 2^m) :
    position w (i+1) = position w i + reconstruct d m w ⟨i,hi⟩ := by
  simp only [position,walk,sum_range_succ,extendWord,dite_eq_left hi]

theorem position_even (w : Row (m+1) (VectorD d)) {i : ℕ} (hi : i ≤ 2^m) :
    position w (2*i) = position (fun j : Idx m ↦ w (even j)) i := by
  induction i with
  | zero => simp [position,walk]
  | succ i ih =>
    have hp : i < 2^m := hi
    let j : Idx m := ⟨i,hp⟩
    rw [show 2*(i+1) = (2*i+1)+1 by omega,
      position_succ w (show 2*i+1 < 2^(m+1) from (odd j).isLt),
      position_succ w (show 2*i < 2^(m+1) from (even j).isLt),ih hp.le,
      position_succ (m := m) _ hp]
    let v := fun j : Idx m ↦ w (even j)
    change position v i + reconstruct d (m+1) w (even j) + reconstruct d (m+1) w (odd j) =
      position v i + reconstruct d m v j
    rw [reconstruct_even,reconstruct_odd]
    funext r
    simp only [v,Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.sub_apply]
    ring

theorem position_odd (w : Row (m+1) (VectorD d)) (i : Idx m) :
    let v := fun j : Idx m ↦ w (even j)
    position w (2*i.val+1) = (1/2:ℝ) • (position v i.val +
      position v (i.val+1) + w (odd i)) := by
  dsimp only
  rw [position_succ w (show 2*i.val < 2^(m+1) from (even i).isLt),position_even w i.isLt.le,
    position_succ (m := m) _ i.isLt]
  let v := fun j : Idx m ↦ w (even j)
  change position v i.val + reconstruct d (m+1) w (even i) = _
  rw [reconstruct_even]
  funext r
  simp only [v,Pi.smul_apply,smul_eq_mul,Pi.add_apply]
  ring

#print axioms reconstruct_raw
#print axioms position_odd
end
end KiwiLean.P5d.Hybrid
