import KiwiLean.R404.MomentExpansion

/-! # The loss from requiring distinct, macroscopically separated centers -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal
open scoped ENNReal NNReal Topology Classical

def thin (r : ℕ) (W : Finset Site) (p : Finset Site → ℝ) : ℕ → Finset Site → ℝ
  | 0,A => p A
  | k+1,A => ∑ i ∈ W.filter (fun i => ¬ close A r i), thin r W p k (insert i A)

theorem thin_le {W : Finset Site} {p : Finset Site → ℝ} {t : ℕ} (h : majorant t p)
    (r k : ℕ) (A : Finset Site) :
    0 ≤ thin r W p k A ∧ thin r W p k A ≤ expand W p k A := by
  induction k generalizing A with
  | zero => exact ⟨(h A).1,le_rfl⟩
  | succ k ih =>
    rw [thin,expand]
    exact ⟨Finset.sum_nonneg fun _ _ => (ih _).1,(Finset.sum_le_sum (fun _ _ => (ih _).2)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ => expand_nn h _ _)⟩

theorem row_diff {K : ℝ} (k1 : 1 ≤ K) {t D : ℕ} (k m : ℕ) (A : Finset Site)
    (rank : Site → ℕ) (inj : InjOn rank A) {W : Finset Site}
    {a b : ℝ} (ap : 0 ≤ a)
    (row : (∑ i ∈ W, step t A i) ≤ b * (((m:ℝ)+1) * capacity t D))
    (f : Finset Site → ℝ)
    (bound : ∀ i ∈ W, ∀ r : Site → ℕ, InjOn r (insert i A : Finset Site) →
      f (insert i A) ≤ a * (price K t r (insert i A) * ladder (budget K * capacity t D) (m+1) k)) :
    (∑ i ∈ W, f (insert i A)) ≤
      a*b * (price K t rank A * ladder (budget K * capacity t D) m (k+1)) := by
  let C := ladder (budget K * capacity t D) (m+1) k
  have bp := zero_le_one.trans (budget_one k1)
  have cp : 0 ≤ a*C := mul_nonneg ap (ladder_nn (mul_nonneg bp (capacity_nn ..)) _ _)
  have get (i : Site) (hi : i ∈ W) := insert_le k1 rank A inj i (f:=f) cp fun r ir =>
    (bound i hi r ir).trans_eq (by unfold C;ring)
  apply (Finset.sum_le_sum get).trans
  rw [← Finset.mul_sum,ladder_next]
  exact (mul_le_mul_of_nonneg_left row
    (mul_nonneg (mul_nonneg (price_nn k1 ..) bp) cp)).trans_eq (by unfold C;ring)

theorem thin_diff {K : ℝ} (k1 : 1 ≤ K) (fr : FrozenOrder K)
    {t : ℕ} (tp : 1 ≤ t) {p : Finset Site → ℝ} (h : majorant t p)
    {W : Finset Site} {z : Site} {D : ℕ} (dp : 1 ≤ D)
    (sub : ∀ i ∈ W, latticeDist z i ≤ D)
    {r : ℕ} (rp : 1 ≤ r) {δ : ℝ} (pos : 0 ≤ δ)
    (small : capacity t r ≤ δ * capacity t D)
    (k m : ℕ) (A : Finset Site) (size : A.card ≤ m)
    (rank : Site → ℕ) (inj : InjOn rank A) :
    expand W p k A - thin r W p k A ≤ (k:ℝ)*((m:ℝ)+k)*δ *
      (price K t rank A * ladder (budget K * capacity t D) m k) := by
  induction k generalizing m A rank with
  | zero => simp [expand,thin]
  | succ k ih =>
    let F := fun B => expand W p k B - thin r W p k B
    let a := (k:ℝ)*((↑(m+1:ℕ):ℝ)+k)*δ
    have row : (∑ i ∈ W, step t A i) ≤ 1 * (((m:ℝ)+1) * capacity t D) := by
      rw [one_mul];exact row_total dp sub t A size
    have rest := row_diff k1 k m A rank inj (show 0 ≤ a by unfold a;positivity)
      row F fun i _ => ih _ _ ((Finset.card_insert_le i A).trans (Nat.succ_le_succ size))
    have cl : (∑ i ∈ W.filter (close A r), step t A i) ≤ (m*δ) * (((m:ℝ)+1) * capacity t D) := by
      apply (row_near W A rp t size).trans
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left small (by positivity))
        (by positivity)).trans_eq (by ring)
    have lost := row_diff k1 k m A rank inj zero_le_one cl (thin r W p k) fun i _ u iu =>
      ((thin_le h r k _).2.trans (expand_le k1 fr tp h dp sub k (m+1) _
        ((Finset.card_insert_le i A).trans (Nat.succ_le_succ size)) u iu)).trans_eq
          (one_mul _).symm
    rw [expand,thin]
    have eq : (∑ i ∈ W, expand W p k (insert i A)) -
        (∑ i ∈ W.filter (fun i => ¬ close A r i), thin r W p k (insert i A)) =
        (∑ i ∈ W, F (insert i A)) +
          (∑ i ∈ W.filter (close A r), thin r W p k (insert i A)) := by
      unfold F
      rw [Finset.sum_sub_distrib]
      have split := Finset.sum_filter_add_sum_filter_not W (close A r)
        (fun i => thin r W p k (insert i A))
      linarith only [split]
    rw [eq]
    apply (add_le_add rest lost).trans
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (price_nn k1 ..)
      (ladder_nn (mul_nonneg (zero_le_one.trans (budget_one k1)) (capacity_nn ..)) _ _))
    unfold a
    push_cast
    nlinarith only [pos,mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) pos]

#print axioms thin_diff
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
