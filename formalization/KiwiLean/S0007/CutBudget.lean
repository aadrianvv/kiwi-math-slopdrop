import KiwiLean.S0007.TreeCuts
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Sharp per-cut estimate for clusters as actual finite fibers, and the
weighted tree bound with the exact coefficient 1/8 (including empty or
massless sides). -/
open Finset
namespace KiwiLean.S0007
noncomputable section
variable {Q V : Type*} [Fintype Q] [DecidableEq Q] [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
def pushWeight (f : V → Q) (w : V → ℝ) (q : Q) : ℝ :=
  ∑ v,if f v=q then w v else 0

omit [DecidableEq V] in
lemma sum_pushWeight (f : V → Q) (w : V → ℝ) (φ : Q → ℝ) :
    ∑ q,pushWeight f w q*φ q = ∑ v,w v*φ (f v) := by
  simp only [pushWeight,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  classical simp

omit [DecidableEq V] in
lemma pushWeight_total (f : V → Q) (w : V → ℝ) :
    weightMass (pushWeight f w)=weightMass w := by
  simpa [weightMass] using sum_pushWeight f w (fun _ ↦ 1)

omit [DecidableEq V] in
lemma pushWeight_numerator (f : V → Q) (w : V → ℝ) (R : Q → Q → ℝ) :
    weightedNumerator (pushWeight f w) R =
    weightedNumerator w (fun i j ↦ R (f i) (f j)) := by
  have point (q) : ∑ r,pushWeight f w r*R q r = ∑ j,w j*R q (f j) :=
    sum_pushWeight f w _
  unfold weightedNumerator weightSum
  congr 1
  simp_rw [mul_assoc, ← Finset.mul_sum, point]
  exact sum_pushWeight f w _

omit [Fintype Q] [DecidableEq Q] [Fintype V] [DecidableEq V] in
lemma balanced_cut_budget {a b x y M : ℝ} (ha : 0≤a) (hb : 0≤b)
    (hx : 0≤x) (hy : 0≤y) (h₁ : x≤a^2) (h₂ : y≤b^2) (hm : x+y≤M) :
    x*y ≤ M*(a+b)^2/8 := by
  let u := Real.sqrt x
  let v := Real.sqrt y
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have hu' : u^2=x := Real.sq_sqrt hx
  have hv' : v^2=y := Real.sq_sqrt hy
  have h₃ : u≤a := by nlinarith
  have h₄ : v≤b := by nlinarith
  have huv : u*v≤a*b := mul_le_mul h₃ h₄ hv ha
  have h₅ : 2*(u*v)≤x+y := by nlinarith [sq_nonneg (u-v)]
  have h₆ := mul_le_mul_of_nonneg_right h₅ (mul_nonneg hu hv)
  have h₇ := mul_le_mul_of_nonneg_left huv (add_nonneg hx hy)
  have h₈ := mul_le_mul_of_nonneg_right hm (mul_nonneg ha hb)
  have h₉ := mul_nonneg (le_trans (add_nonneg hx hy) hm) (sq_nonneg (a-b))
  calc
    x*y = (u*v)*(u*v) := by rw [← hu',← hv']; ring
    _ ≤ (x+y)*(u*v)/2 := by linarith only [h₆]
    _ ≤ (x+y)*(a*b)/2 := by linarith only [h₇]
    _ ≤ M*(a*b)/2 := by linarith only [h₈]
    _ ≤ _ := by nlinarith only [h₉]

omit [Fintype V] [DecidableEq V] in
lemma massOn_sum (w : Q → ℝ) (L : Finset Q) : massOn w L=∑ i∈L,w i := by
  classical simp [massOn,weightMass,onSet]

omit [Fintype V] [DecidableEq V] in
lemma cut_budget_of_clusters (a w : Q → ℝ) (ha : ∀ q, 0≤a q)
    (hw : ∀ q,0≤w q) (hb : ∀ q, w q ≤ (a q)^2) {M : ℝ} (hM : weightMass w ≤ M)
    (L : Finset Q) :
    massOn w L * massOn w Lᶜ ≤ M*(∑ q,a q)^2/8 := by
  classical
  have mass_bound (t : Finset Q) : massOn w t≤ (∑ i∈t,a i)^2 := by
    rw [massOn_sum]; exact (Finset.sum_le_sum fun i _ ↦ hb i).trans
      (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ ha i)
  have pos (t : Finset Q) : 0≤massOn w t := by rw [massOn_sum]; exact Finset.sum_nonneg fun i _ ↦ hw i
  have hm : massOn w L + massOn w Lᶜ ≤ M := by
    rwa [massOn_sum,massOn_sum,Finset.sum_add_sum_compl] 
  have hl := balanced_cut_budget (a:=∑ i∈L,a i) (b:=∑ i∈Lᶜ,a i)
    (Finset.sum_nonneg fun i _ ↦ ha i) (Finset.sum_nonneg fun i _ ↦ ha i) (pos _) (pos _)
    (mass_bound _) (mass_bound _) hm
  rwa [Finset.sum_add_sum_compl] at hl

omit [Fintype V] [DecidableEq V] in
theorem tree_cluster_budget (T : SimpleGraph Q) [DecidableRel T.Adj] (hT : T.IsTree)
    (r : Q) (a w : Q → ℝ) (ha : ∀ q,0≤a q) (hw : ∀ q,0≤w q)
    (hb : ∀ q,w q≤(a q)^2) {M : ℝ} (hM : weightMass w≤M) :
    weightedNumerator w (fun i j ↦ (T.dist i j:ℝ)) ≤
      T.edgeFinset.card * (M*(∑ q,a q)^2/8) := by
  rw [tree_weighted_distance T hT r]
  calc
    _ ≤ ∑ _e∈T.edgeFinset,M*(∑ q,a q)^2/8 :=
      Finset.sum_le_sum fun _ _ ↦ cut_budget_of_clusters a w ha hw hb hM _
    _ = _ := by simp

#print axioms tree_cluster_budget
end
end KiwiLean.S0007
