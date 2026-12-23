import KiwiLean.S0007.CutBudget
import Mathlib.Data.Finset.Max

/-! Quantitative inverse to the sharp cut budget. For a near-best edge the two
sides are balanced, each contains a single cluster carrying all but O(g/n)
vertices, and its own missing degree-square mass is O(g). Everything is
finite: there is no compactness or subsequence premise. -/
namespace KiwiLean.S0007
noncomputable section
open Finset
variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- Joint slack decomposition: the gap controls size imbalance and the
loss in the geometric mean of the heavy masses *at once*. -/
theorem inverse_cut_budget {a b x y M : ℝ} (ha : 0≤a) (hb : 0≤b) (hx : 0≤x)
    (hy : 0≤y) (h₁ : x≤a^2) (h₂ : y≤b^2) (hM : 0<M) (hxy : x+y≤M) :
    let g := (a+b)^2/8-x*y/M
    (a-b)^2 ≤ 8*g ∧ b*(a^2-x) ≤ 4*a*g ∧ a*(b^2-y) ≤ 4*b*g := by
  let u := Real.sqrt x
  let v := Real.sqrt y
  let g := (a+b)^2/8-x*y/M
  have up : 0≤u := Real.sqrt_nonneg _
  have vp : 0≤v := Real.sqrt_nonneg _
  have ue : u^2=x := Real.sq_sqrt hx
  have ve : v^2=y := Real.sq_sqrt hy
  have ua : u≤a := by nlinarith
  have vb : v≤b := by nlinarith
  have uvp := mul_nonneg up vp
  have bound : x*y/M≤u*v/2 := by
    apply (div_le_iff₀ hM).2
    have h := mul_le_mul_of_nonneg_right
      (show 2*(u*v)≤M from (by nlinarith [sq_nonneg (u-v)] : 2*(u*v)≤x+y).trans hxy) uvp
    rw [← ue,← ve]
    nlinarith only [h]
  have joint : (a-b)^2+4*(a*b-u*v) ≤ 8*g := by dsimp [g]; linarith only [bound]
  have p := mul_le_mul ua vb vp ha
  have loss : a*b-u*v≤2*g := by nlinarith only [joint,sq_nonneg (a-b)]
  have gp : 0≤g := by nlinarith only [joint,p,sq_nonneg (a-b)]
  have ab : b*(a-u)≤2*g := by nlinarith only [loss,mul_nonneg up (sub_nonneg.mpr vb)]
  have ba : a*(b-v)≤2*g := by nlinarith only [loss,mul_nonneg vp (sub_nonneg.mpr ua)]
  change (a-b)^2≤8*g ∧ b*(a^2-x)≤4*a*g ∧ a*(b^2-y)≤4*b*g
  refine ⟨by nlinarith only [joint,p],?_,?_⟩
  · have hh := mul_le_mul ab (by linarith : a+u≤2*a) (add_nonneg ha up) (by linarith : 0≤2*g)
    rw [← ue]; nlinarith only [hh]
  · have hh := mul_le_mul ba (by linarith : b+v≤2*b) (add_nonneg hb vp) (by linarith : 0≤2*g)
    rw [← ve]; nlinarith only [hh]

omit [Fintype Q] in
/-- A side with nearly square total mass must contain an actual single
dominant cluster, whose own missing internal edge weight is no larger
than the deficit on the whole side. In particular no pair of medium-sized
components can masquerade as one dense end. -/
theorem dominant_cut_cluster (a w : Q → ℝ) (ha : ∀ i,0≤a i) (hw : ∀ i,w i≤(a i)^2)
    (C : Finset Q) (hc : C.Nonempty) :
    ∃ p∈C,
      let A := ∑ i∈C,a i
      let W := ∑ i∈C,w i
      A*(A-a p) ≤ A^2-W ∧ (a p)^2-w p ≤ A^2-W ∧
        ∑ i∈C.erase p,w i ≤ (A-a p)^2 := by
  classical
  obtain ⟨p,hp,hmax⟩ := Finset.exists_max_image C a hc
  refine ⟨p,hp,?_⟩
  let A := ∑ i∈C,a i
  let W := ∑ i∈C,w i
  have sqrest := Finset.sum_sq_le_sq_sum_of_nonneg (s:=C.erase p) (fun i _ ↦ ha i)
  have old := Finset.add_sum_erase C a hp
  have oldw := Finset.add_sum_erase C w hp
  have ae : ∑ i∈C.erase p,a i=A-a p := by dsimp [A]; linarith only [old]
  have we : ∑ i∈C.erase p,w i=W-w p := by dsimp [W]; linarith only [oldw]
  have smax : W≤A*a p := by
    dsimp [W,A]; rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi ↦ (hw i).trans (by
      rw [pow_two]; exact mul_le_mul_of_nonneg_left (hmax i hi) (ha i))
  have rest : ∑ i∈C.erase p,w i≤(A-a p)^2 := by
    rw [← ae]
    exact (Finset.sum_le_sum fun i _ ↦ hw i).trans sqrest
  have ap : a p≤A := Finset.single_le_sum (fun i _ ↦ ha i) hp
  change A*(A-a p)≤A^2-W ∧ (a p)^2-w p≤A^2-W ∧ _
  refine ⟨by nlinarith only [smax],?_,rest⟩
  rw [we] at rest
  nlinarith only [rest,mul_nonneg (ha p) (sub_nonneg.mpr ap)]

/-- A finite family of genuine distinct edge cuts with near-sharp total
contribution has one edge of deficit at most the average deficit. -/
theorem near_saturating_tree_edge {E : Type*} (F : Finset E) (hn : F.Nonempty)
    (u : E → ℝ) (B Δ : ℝ) (hdef : (F.card:ℝ)*B-(∑ e∈F,u e)≤Δ) :
    ∃ e∈F,B-u e≤Δ/F.card := by
  classical
  obtain ⟨e,he,hmax⟩ := Finset.exists_max_image F u hn
  refine ⟨e,he,?_⟩
  have hsum : ∑ j∈F,u j≤F.card*u e := by
    simpa using Finset.sum_le_sum (fun j hj ↦ hmax j hj)
  apply (le_div_iff₀ (by exact_mod_cast Finset.card_pos.mpr hn : (0:ℝ)<F.card)).2
  nlinarith only [hdef,hsum]

#print axioms inverse_cut_budget
#print axioms dominant_cut_cluster
#print axioms near_saturating_tree_edge
end
end KiwiLean.S0007
