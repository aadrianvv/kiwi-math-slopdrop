import KiwiLean.R552.ChangedEdges
import KiwiLean.R552.SwitchMean

/-!
# An exponential tilt for the number of selected wrong edges

Split by the entire set of wrong edges, and use the exact prescribed-set
bound. A single exponential moment and a tangent-line inequality avoid
any cutoff based on the number of wrong edges.
-/

set_option autoImplicit false
noncomputable section
open Finset
namespace KiwiLean.R552.High
open Sparse Switch

variable {q d : ℕ} (G : SimpleGraph (BlockVertices q d))

def wrong := additions G (blockGraph q d)
def selected (M : Finset (Sym2 (BlockVertices q d))) := wrong G ∩ M
def edits : ℝ := ((wrong G).card:ℝ) / d
def selectedCount (M : Finset (Sym2 (BlockVertices q d))) : ℝ :=
  ((selected G M).card:ℝ)

private lemma power_budget (hd : 0 < d) :
    (∑ F ∈ (wrong G).powerset, (Real.exp 2 / d)^F.card) ≤
      Real.exp (Real.exp 2 * edits G) := by
  have he := prod_one_add (wrong G) (f := fun _ => Real.exp 2 / (d:ℝ))
  simp only [prod_const] at he
  rw [← he,edits,show Real.exp 2 * (↑(wrong G).card / (d:ℝ)) =
    ↑(wrong G).card * (Real.exp 2 / (d:ℝ)) by ring,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity)
    (by rw [add_comm]; exact Real.add_one_le_exp _) _

lemma selected_tilt (hd : 0 < d) (k : ℕ) :
    (∑ M : SizedMatching G k, Real.exp (selectedCount G M.1)) ≤
      Real.exp (Real.exp 2 * edits G) * matchingCount (blockGraph q d) k := by
  classical
  have hh : ∀ M ∈ (univ : Finset (SizedMatching G k)), selected G M.1 ∈ (wrong G).powerset :=
    fun M _ => mem_powerset.mpr inter_subset_left
  unfold selectedCount
  rw [← sum_fiberwise_of_maps_to' hh (fun F => Real.exp (F.card:ℝ))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (power_budget G hd) (Nat.cast_nonneg _))
  rw [sum_mul]
  refine sum_le_sum fun F hF => ?_
  have h := prescribed_bound hd G k F
  rw [← fiber_eq_prescribed (mem_powerset.mp hF)] at h
  have hr : (univ.filter (fun M : SizedMatching G k => selected G M.1 = F)).card =
      fiber (wrong G) (fun M : SizedMatching G k => M.1) F := by
    simp only [fiber,Nat.card_eq_fintype_card,Fintype.card_subtype,selected]
    congr 1
  rw [sum_const,nsmul_eq_mul,hr]
  refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans_eq ?_
  have hs : Real.exp (F.card:ℝ) = Real.exp 1 ^ F.card := by
    simpa only [mul_one] using Real.exp_nat_mul (1:ℝ) F.card
  rw [hs,show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
  rw [show (Real.exp 1 * Real.exp 1) / (d:ℝ) = (Real.exp 1 / d) * Real.exp 1 by ring,mul_pow]
  ring

lemma selected_mgf (hd : 0 < d) {x : ℝ} (hx : 0 ≤ x) :
    gibbsMean G x (fun M => Real.exp (selectedCount G M)) ≤
      Real.exp (Real.exp 2 * edits G + logDiscrepancy G q d x) := by
  rw [gibbsMean,logDiscrepancy,Real.exp_add,Real.exp_sub,
    Real.exp_log (matchValue_pos _ hx),Real.exp_log (matchValue_pos _ hx),← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (matchValue_pos _ hx).le
  rw [matchValue_sum,mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (selected_tilt G hd k) (pow_nonneg hx k)

lemma mean_exp {V : Type*} [Fintype V] (H : SimpleGraph V) {x : ℝ} (hx : 0 ≤ x)
    (f : Test V) {c : ℝ} (he : gibbsMean H x (fun M => Real.exp (f M)) ≤ Real.exp c) :
    gibbsMean H x f ≤ c := by
  have hh : gibbsMean H x (fun M => f M + (1-c) * 1) ≤
      gibbsMean H x (fun M => (Real.exp c)⁻¹ * Real.exp (f M)) := by
    apply mean_le H hx
    intro M _
    rw [mul_comm (Real.exp c)⁻¹,← div_eq_mul_inv,← Real.exp_sub]
    linarith [Real.add_one_le_exp (f M-c)]
  rw [mean_add,mean_mul,mean_mul,gibbsMean_one H hx] at hh
  have h := mul_le_mul_of_nonneg_left he (inv_nonneg.mpr (Real.exp_pos c).le)
  rw [inv_mul_cancel₀ (Real.exp_pos c).ne'] at h
  linarith

theorem mean_selected (hd : 0 < d) {x : ℝ} (hx : 0 ≤ x) :
    gibbsMean G x (selectedCount G) ≤ Real.exp 2 * edits G + logDiscrepancy G q d x :=
  mean_exp G hx _ (selected_mgf G hd hx)

#print axioms mean_selected
end KiwiLean.R552.High
