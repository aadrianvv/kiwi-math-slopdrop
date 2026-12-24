import KiwiLean.R411.NodalPolynomial
import Mathlib.Data.Finset.Sort

/-! # The Lipschitz bound on interpolation remainders

The same coefficient argument handles the original grid and a grid with
one node replaced. The latter comparison will control the variation of
the remainder on the near interval.
-/
noncomputable section
namespace KiwiLean.R411.Central
open Polynomial Finset Nodes

variable {m : ℕ} {z : Fin m → ℝ} {B r x y : ℝ} {p q : ℝ[X]} {Y : ℝ → ℝ}

def tailScale (z : Fin m → ℝ) (r : ℝ) :=
  ((m+1).factorial:ℝ) * |(tailPoly z r).coeff (m+1)|

structure BaseData (z : Fin m → ℝ) (B r : ℝ) (p : ℝ[X]) (Y : ℝ → ℝ) : Prop where
  positive : ∀ i, 0 < z i
  upper : ∀ i, z i ≤ 2*B
  injective : Function.Injective z
  order : 0 < r
  smooth : ContDiff ℝ m Y
  scale : 0 < tailScale z r
  lip : ∀ x ∈ Set.Icc 0 (2*B), ∀ y ∈ Set.Icc 0 (2*B),
    |iteratedDeriv m Y x - iteratedDeriv m Y y| ≤ tailScale z r * |x-y|
  degree : p.natDegree ≤ m
  zero : Y 0 = p.eval 0
  match_nodes : ∀ i, Y (z i) = p.eval (z i)

private theorem ordered {s : Finset ℝ} (hc : s.card = m+2)
    (hs : ∀ t ∈ s, t ∈ Set.Icc 0 (2*B) ∧ Y t = q.eval t) :
    Agrees Y q 0 (2*B) (m+2) :=
  ⟨s.orderEmbOfFin hc,(s.orderEmbOfFin hc).strictMono,fun i => hs _ (s.orderEmbOfFin_mem hc i)⟩

private theorem BaseData.coeff (h : BaseData z B r p Y) {w : ℝ}
    (hd : q.natDegree ≤ m)
    (he : Agrees Y (q + tailPoly z r * C w) 0 (2*B) (m+2)) : |w| ≤ 1 := by
  have hh : (q + tailPoly z r * C w).natDegree ≤ m+1 :=
    (natDegree_add_le ..).trans (max_le (by omega)
      ((natDegree_mul_C_le ..).trans (tailPoly_degree z r)))
  have hb := he.coefficient h.smooth hh h.lip
  rw [coeff_add,coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < m+1),
    zero_add,coeff_mul_C,abs_mul,← mul_assoc] at hb
  exact (mul_le_iff_le_one_right h.scale).mp hb

private theorem agreements {s : Finset (Fin m)} (h : BaseData z B r p Y)
    (hB : 0 ≤ B) (h0 : p.eval 0 = q.eval 0)
    (hn : ∀ i ∈ s, p.eval (z i) = q.eval (z i)) (w : ℝ) :
    ∀ t ∈ insert 0 (s.image z), t ∈ Set.Icc 0 (2*B) ∧
      Y t = (q + tailPoly z r * C w).eval t := by
  intro t ht
  rw [eval_add,eval_mul,tailPoly_eval]
  rcases mem_insert.mp ht with h'|h'
  · subst t
    exact ⟨⟨le_rfl,by positivity⟩,by simp [h.zero,h0]⟩
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp h'
    exact ⟨⟨(h.positive i).le,h.upper i⟩,
      by rw [node_Q_zero h.positive,mul_zero,neg_zero,zero_mul,add_zero,h.match_nodes,hn i hi]⟩

theorem BaseData.rem_bound (h : BaseData z B r p Y)
    (hx : 0 < x) (hb : x ≤ 2*B) (hne : ∀ i, x ≠ z i) :
    |remValue z p r Y x| ≤ 1 := by
  classical
  have h0 : (0:ℝ) ∉ univ.image z := by
    intro ht
    obtain ⟨i,_,hi⟩ := mem_image.mp ht
    exact (h.positive i).ne hi.symm
  have hx' : x ∉ insert 0 (univ.image z) := by
    simp only [mem_insert,mem_image,mem_univ,true_and,not_or,not_exists]
    exact ⟨hx.ne',fun i => (hne i).symm⟩
  apply h.coeff h.degree
  apply ordered (s := insert x (insert 0 (univ.image z)))
  · rw [card_insert_of_notMem hx',card_insert_of_notMem h0,card_image_of_injective _ h.injective,
      card_univ,Fintype.card_fin]
  intro t ht
  rcases mem_insert.mp ht with h'|h'
  · subst t
    rw [eval_add,eval_mul,eval_C]
    exact ⟨⟨hx.le,hb⟩,rem_identity z (tail_ne z h.positive h.order hx hne)⟩
  exact agreements h (by linarith) rfl (fun _ _ => rfl) _ _ h'

theorem BaseData.pair_bound (h : BaseData z B r p Y)
    (j : Fin m) (hx : 0 < x) (hy : x < y) (hu : ∀ i, y < z i)
    (hd : q.natDegree ≤ m) (h0 : p.eval 0 = q.eval 0)
    (hn : ∀ i, i ≠ j → p.eval (z i) = q.eval (z i)) {w : ℝ}
    (hex : Y x = (q + tailPoly z r * C w).eval x)
    (hey : Y y = (q + tailPoly z r * C w).eval y) : |w| ≤ 1 := by
  classical
  let s := univ.erase j
  have h0' : (0:ℝ) ∉ s.image z := by
    intro ht
    obtain ⟨i,_,hi⟩ := mem_image.mp ht
    exact (h.positive i).ne hi.symm
  have hx' : x ∉ insert 0 (s.image z) := by
    simp only [mem_insert,mem_image,not_or,not_exists]
    exact ⟨hx.ne',fun i hi => (hy.trans (hu i)).ne' hi.2⟩
  have hy' : y ∉ insert x (insert 0 (s.image z)) := by
    simp only [mem_insert,mem_image,not_or,not_exists]
    exact ⟨hy.ne', (hx.trans hy).ne',fun i hi => (hu i).ne' hi.2⟩
  apply h.coeff hd
  apply ordered (s := insert y (insert x (insert 0 (s.image z))))
  · rw [card_insert_of_notMem hy',card_insert_of_notMem hx',card_insert_of_notMem h0',
      card_image_of_injective _ h.injective,show s.card = m-1 by simp [s,card_erase_of_mem]]
    have := j.isLt
    omega
  have hb := (hu j).le.trans (h.upper j)
  intro t ht
  rcases mem_insert.mp ht with h'|h'
  · subst t; exact ⟨⟨(hx.trans hy).le,hb⟩,hey⟩
  rcases mem_insert.mp h' with h''|h''
  · subst t; exact ⟨⟨hx.le,hy.le.trans hb⟩,hex⟩
  exact agreements h (by linarith) h0 (fun i hi => hn i (mem_erase.mp hi).1) w t h''

#print axioms BaseData.rem_bound
#print axioms BaseData.pair_bound
end KiwiLean.R411.Central
