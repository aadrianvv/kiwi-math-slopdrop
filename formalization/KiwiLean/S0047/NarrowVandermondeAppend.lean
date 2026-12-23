import KiwiLean.S0047.NarrowVandermonde
/-! Exact Vandermonde block product and its two positivity consequences. -/
namespace KiwiLean.S0047.Slonim
noncomputable section
open Matrix Finset

def orderedDifference {d : ℕ} (x : Fin d→ℝ) (i j : Fin d) : ℝ := if i<j then x j-x i else 1
private theorem det_ordered {d : ℕ} (x : Fin d→ℝ) : (vandermonde x).det=∏ i,∏ j,orderedDifference x i j := by
  rw [det_vandermonde]; apply Finset.prod_congr rfl; intro i _
  have he : Ioi i=univ.filter (i<·) := by ext j; simp
  rw [he,Finset.prod_filter]; rfl

theorem det_append_blocks {a b : ℕ} (x : Fin a→ℝ) (y : Fin b→ℝ) :
    (vandermonde (Fin.append x y)).det=(vandermonde x).det*(vandermonde y).det*(∏ i : Fin a,∏ j : Fin b,(y j-x i)) := by
  have lr (i : Fin a) (j : Fin b) : Fin.castAdd b i<Fin.natAdd a j := by change i.val<a+j.val; omega
  have ll (i j : Fin a) : Fin.castAdd b i<Fin.castAdd b j ↔ i<j := Iff.rfl
  have rr (i j : Fin b) : Fin.natAdd a i<Fin.natAdd a j ↔ i<j := by change a+i.val<a+j.val ↔ i.val<j.val; omega
  have L (i : Fin a) : (∏ j,orderedDifference (Fin.append x y) (Fin.castAdd b i) j) =
      (∏ j,orderedDifference x i j)*(∏ j,(y j-x i)) := by
    rw [Fin.prod_univ_add]; simp only [orderedDifference,Fin.append_left,Fin.append_right,ll,lr,ite_true]
  have R (i : Fin b) : (∏ j,orderedDifference (Fin.append x y) (Fin.natAdd a i) j)=∏ j,orderedDifference y i j := by
    rw [Fin.prod_univ_add]; simp only [orderedDifference,Fin.append_left,Fin.append_right,rr,fun j => (lr j i).not_gt,ite_false,Finset.prod_const_one,one_mul]
  rw [det_ordered,Fin.prod_univ_add,det_ordered,det_ordered]; simp_rw [L,R]; rw [Finset.prod_mul_distrib]; ring

theorem joint_column_nonnegative {a b : ℕ} (x : Fin a→ℝ) (y : Fin b→ℝ) (hx : StrictMono x) (hxy : ∀ i j,x i<y j) :
    0 ≤ (vandermonde (Fin.append x y)).det*(vandermonde y).det := by
  rw [det_append_blocks]; have h : 0<∏ i : Fin a,∏ j : Fin b,(y j-x i) := Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => sub_pos.mpr (hxy i j)
  have := sorted_vandermonde_pos x hx; nlinarith [mul_nonneg (mul_pos this h).le (sq_nonneg (vandermonde y).det)]

theorem joint_column_positive {a b : ℕ} (x : Fin a→ℝ) (y : Fin b→ℝ) (hx : StrictMono x) (hxy : ∀ i j,x i<y j) (hy : Function.Injective y) :
    0 < (vandermonde (Fin.append x y)).det*(vandermonde y).det := by
  rw [det_append_blocks]; have h : 0<∏ i : Fin a,∏ j : Fin b,(y j-x i) := Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => sub_pos.mpr (hxy i j)
  have := sorted_vandermonde_pos x hx; nlinarith [mul_pos (mul_pos this h) (sq_pos_of_ne_zero (det_vandermonde_ne_zero_iff.mpr hy))]
#print axioms joint_column_nonnegative
#print axioms joint_column_positive
end
end KiwiLean.S0047.Slonim
