import KiwiLean.R552.Codegrees

/-!
# Rounding rows of the common-neighbor matrix

Cut each row at half the regular degree and charge its L¹ error
to twice its quadratic deficit divided by d, as in LINEAR (2).
-/

set_option autoImplicit false
noncomputable section
open Finset
namespace KiwiLean.R552.Rounding
open Switch

variable {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ}

def cut (d : ℕ) (a : V) : Finset V :=
  univ.filter (fun b => (d:ℝ) < 2*common G a b)

def loss (d : ℕ) (a b : V) : ℝ :=
  if b ∈ cut G d a then d - common G a b else common G a b

def rowLoss (d : ℕ) (a : V) : ℝ := ∑ b, loss G d a b

def triangleAt (a : V) : ℝ := ∑ u ∈ G.neighborFinset a, common G a u

def Good (d : ℕ) (a : V) : Prop :=
  1000 * deficitAt G d a ≤ (d:ℝ)^3 ∧ 1000 * triangleAt G a ≤ (d:ℝ)^2

instance (d : ℕ) (a : V) : Decidable (Good G d a) := by
  unfold Good; infer_instance

@[simp] lemma mem_cut {a b : V} : b ∈ cut G d a ↔ (d:ℝ) < 2*common G a b := by
  simp [cut]

lemma cut_comm {a b : V} : b ∈ cut G d a ↔ a ∈ cut G d b := by
  rw [mem_cut,mem_cut,common_symm G a b]

lemma triangleAt_nonneg (a : V) : 0 ≤ triangleAt G a :=
  sum_nonneg fun u _ => common_nonneg G a u

lemma loss_nonneg (hr : G.IsRegularOfDegree d) (a b : V) : 0 ≤ loss G d a b := by
  unfold loss
  split
  · exact sub_nonneg.mpr (common_le G hr a b)
  · exact common_nonneg G a b

lemma rowLoss_nonneg (hr : G.IsRegularOfDegree d) (a : V) : 0 ≤ rowLoss G d a :=
  sum_nonneg fun b _ => loss_nonneg G hr a b

lemma rowLoss_bound (hr : G.IsRegularOfDegree d) (a : V) :
    d * rowLoss G d a ≤ 2 * deficitAt G d a := by
  simp only [rowLoss,deficitAt,mul_sum]
  refine sum_le_sum fun b _ => ?_
  unfold loss
  split
  · next h =>
      have he := (mem_cut G).mp h
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right he.le (sub_nonneg.mpr (common_le G hr a b))
  · next h =>
      have he := not_lt.mp (mt (mem_cut G).mpr h)
      have hh := mul_le_mul_of_nonneg_left he (common_nonneg G a b)
      linarith

lemma loss_on (hr : G.IsRegularOfDegree d) (a : V) {S : Finset V}
    (h : S ⊆ cut G d a) :
    (∑ b ∈ S, (d - common G a b)) ≤ rowLoss G d a := by
  refine le_trans (sum_congr rfl fun b hb => (ite_eq_left (h hb)).symm :
    (∑ b ∈ S, (d - common G a b)) = ∑ b ∈ S, loss G d a b).le ?_
  exact sum_le_sum_of_subset_of_nonneg (subset_univ S) fun b _ _ => loss_nonneg G hr a b

lemma loss_off (hr : G.IsRegularOfDegree d) (a : V) {S : Finset V}
    (h : ∀ b ∈ S, b ∉ cut G d a) :
    (∑ b ∈ S, common G a b) ≤ rowLoss G d a := by
  refine le_trans (sum_congr rfl fun b hb => (ite_eq_right (h b hb)).symm :
    (∑ b ∈ S, common G a b) = ∑ b ∈ S, loss G d a b).le ?_
  exact sum_le_sum_of_subset_of_nonneg (subset_univ S) fun b _ _ => loss_nonneg G hr a b

theorem cut_error (hr : G.IsRegularOfDegree d) (a : V) :
    |((cut G d a).card : ℝ) - d| * d ≤ rowLoss G d a := by
  let f (b : V) : ℝ := if b ∈ cut G d a then d else 0
  have he : ∑ b, f b = ((cut G d a).card : ℝ)*d := by
    have hu : univ.filter (· ∈ cut G d a) = cut G d a := by ext; simp
    rw [show (∑ b, f b) = ∑ _b ∈ univ with _b ∈ cut G d a, (d:ℝ) from (sum_filter _ _).symm,
      hu,sum_const,nsmul_eq_mul]
  have hf : (↑(cut G d a).card - (d:ℝ))*d = ∑ b, (f b - common G a b) := by
    rw [sum_sub_distrib,he,common_row G hr]
    ring
  rw [show |((cut G d a).card : ℝ) - d| * d = |((↑(cut G d a).card - (d:ℝ))*d)| by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)], hf]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_)
  by_cases hb : b ∈ cut G d a
  · simp only [f,loss,ite_eq_left hb,le_refl,abs_of_nonneg (sub_nonneg.mpr (common_le G hr a b))]
  · simp only [f,loss,ite_eq_right hb,le_refl,zero_sub,abs_neg,abs_of_nonneg (common_nonneg G a b)]

lemma good_loss (hr : G.IsRegularOfDegree d) (hd : 0 < (d:ℝ)) {a : V} (ha : Good G d a) :
    500 * rowLoss G d a ≤ (d:ℝ)^2 := by
  apply le_of_mul_le_mul_left _ hd
  linarith [ha.1,rowLoss_bound G hr a]

lemma good_cut (hr : G.IsRegularOfDegree d) (hd : 0 < (d:ℝ)) {a : V} (ha : Good G d a) :
    499*d ≤ 500 * ((cut G d a).card : ℝ) ∧ 500 * ((cut G d a).card : ℝ) ≤ 501*d := by
  have he : 500 * |((cut G d a).card : ℝ) - d| ≤ d := by
    apply le_of_mul_le_mul_right _ hd
    linarith [good_loss G hr hd ha,cut_error G hr a]
  constructor <;> linarith [le_abs_self (((cut G d a).card : ℝ)-d),
    neg_le_abs (((cut G d a).card : ℝ)-d)]

#print axioms cut_error
#print axioms rowLoss_bound
end KiwiLean.R552.Rounding
