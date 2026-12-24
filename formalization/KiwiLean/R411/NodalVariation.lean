import KiwiLean.R411.NodalAgreements

/-! # The two monotonicity inequalities for the near remainder

Replace the last node by two points x < y. The resulting interpolant
has leading coefficient scaled by the divided difference of
`(L-t) w(t)`. The Lipschitz estimate thus gives both monotonicities
without differentiating a simplex average.
-/
noncomputable section
namespace KiwiLean.R411.Central
open Polynomial Finset Filter
open scoped Topology

variable {m : ℕ} {z : Fin m → ℝ} {B r x y t : ℝ} {p : ℝ[X]} {Y : ℝ → ℝ}

theorem BaseData.variation (h : BaseData z B r p Y)
    (j : Fin m) (hx : 0 < x) (hy : x < y) (hu : ∀ i, y < z i) :
    |(z j-x)*remValue z p r Y x - (z j-y)*remValue z p r Y y| ≤ y-x := by
  let v := fun t => (z j-t)*remValue z p r Y t
  let a := (v x-v y)/(y-x)
  let b := v x + a*x
  let q := p + C ((a*z j-b)/(r*z j)) * (X*productPoly z (univ.erase j))
  have hb : b = v y + a*y := by
    have hh : a*(y-x) = v x-v y := div_mul_cancel₀ _ (sub_pos.mpr hy).ne'
    unfold b
    linarith only [hh]
  have hq : q.natDegree ≤ m :=
    (natDegree_add_le ..).trans (max_le h.degree
      ((natDegree_C_mul_le ..).trans (deleted_degree z j)))
  have eq (s : ℝ) : q.eval s = p.eval s + (a*z j-b)/(r*z j)*(s*deleted z j s) := by
    unfold q
    rw [eval_add,eval_mul,eval_C,eval_mul,eval_X,productPoly_eval]
    rfl
  have hn (i : Fin m) (hij : i ≠ j) : p.eval (z i) = q.eval (z i) := by
    rw [eq,other_deleted_zero h.positive hij]
    ring
  have he (s : ℝ) (hs : 0 < s) (ht : ∀ i, s < z i) (hv : b = v s + a*s) :
      Y s = (q + tailPoly z r * C a).eval s := by
    have hh := rem_identity (p := p) (Y := Y) z
      (tail_ne z h.positive h.order hs (fun i => (ht i).ne))
    rw [eval_add,eq,eval_mul,eval_C,hv,hh,tailPoly_eval,node_split z j]
    have hj := h.positive j
    have hr := h.order
    unfold v
    field_simp
    ring
  have hh : |a| ≤ 1 := h.pair_bound j hx hy hu hq (by rw [eq]; ring)
    hn (he x hx (fun i => hy.trans (hu i)) rfl) (he y (hx.trans hy) hu hb)
  rw [show a = (v x-v y)/(y-x) from rfl, abs_div,abs_of_pos (sub_pos.mpr hy),
    div_le_one (sub_pos.mpr hy)] at hh
  exact hh

theorem BaseData.monotonicity (h : BaseData z B r p Y)
    (i j : Fin m) (hi : ∀ l, z i ≤ z l) :
    AntitoneOn (fun s => (z j-s)*(1+remValue z p r Y s)) (Set.Ioo 0 (z i)) ∧
    AntitoneOn (fun s => (z j-s)*(1-remValue z p r Y s)) (Set.Ioo 0 (z i)) := by
  constructor <;> intro x hx y hy hxy <;> rcases hxy.eq_or_lt with rfl|hxy
  · exact le_rfl
  · have hh := abs_le.mp (h.variation j hx.1 hxy (fun l => hy.2.trans_le (hi l)))
    linarith only [hh.1]
  · exact le_rfl
  · have hh := abs_le.mp (h.variation j hx.1 hxy (fun l => hy.2.trans_le (hi l)))
    linarith only [hh.2]

theorem BaseData.derivative (h : BaseData z B r p Y) (i : Fin m)
    (ht : 0 < t) (hn : ∀ j, t < z j) : DifferentiableAt ℝ (remValue z p r Y) t := by
  have hm : 1 ≤ m := Nat.zero_lt_of_lt i.isLt
  have hd := h.smooth.differentiable (by exact_mod_cast (show m ≠ 0 by omega)) t
  exact (hd.sub (p.hasDerivAt t).differentiableAt).div
    ((tailPoly z r).hasDerivAt t).differentiableAt
    (tail_ne z h.positive h.order ht (fun j => (hn j).ne))

#print axioms BaseData.variation
#print axioms BaseData.monotonicity
end KiwiLean.R411.Central
