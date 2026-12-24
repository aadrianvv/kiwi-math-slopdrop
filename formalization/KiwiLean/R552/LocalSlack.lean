import KiwiLean.R552.LocalComparison

/-! # Exact two-part local slack in the deletion inequality

The discrepancy is the triangle correction plus half the oriented
degree mismatch sum. This is the finite identity in QUADRATIC (3);
it precedes every expectation, derivative, or asymptotic estimate.
-/

set_option autoImplicit false

open Set Finset
open scoped BigOperators
noncomputable section
namespace KiwiLean.R552

variable {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

def wedgeCorrection (M : Finset (Sym2 V)) (h : ℕ → ℝ) : ℝ :=
  ∑ u ∈ free M, ∑ v ∈ freeNeighbors G M u, ∑ w ∈ (freeNeighbors G M v).erase u,
    if G.Adj u w then h (freeDegree G M u - 2) - h (freeDegree G M u - 1) else 0

def degreeCorrection (M : Finset (Sym2 V)) (h : ℕ → ℝ) : ℝ :=
  (1/2:ℝ) * freeEdgeSum G M (fun u v =>
    ((freeDegree G M v : ℝ) - (freeDegree G M u : ℝ)) *
      (h (freeDegree G M u - 1) - h (freeDegree G M v - 1)))

def graphSlack (M : Finset (Sym2 V)) (h : ℕ → ℝ) : ℝ :=
  wedgeCorrection G M h + degreeCorrection G M h

private theorem next_real (M : Finset (Sym2 V)) {u v : V} (hu : u ∈ free M)
    (hv : v ∈ freeNeighbors G M u) :
    (↑(freeDegree G M v - 1):ℝ) - (↑(freeDegree G M u - 1):ℝ) =
      (freeDegree G M v : ℝ) - (freeDegree G M u : ℝ) := by
  have huv := (mem_freeNeighbors G).mp hv
  have hvu : u ∈ freeNeighbors G M v := (mem_freeNeighbors G).mpr ⟨hu,huv.2.symm⟩
  have hu' : 1 ≤ freeDegree G M u := Finset.card_pos.mpr ⟨v,hv⟩
  have hv' : 1 ≤ freeDegree G M v := Finset.card_pos.mpr ⟨u,hvu⟩
  rw [Nat.cast_sub hv',Nat.cast_sub hu',Nat.cast_one,sub_sub_sub_cancel_right]

private theorem degreeCorrection_eq (M : Finset (Sym2 V)) (h : ℕ → ℝ) :
    degreeCorrection G M h +
      ∑ u ∈ free M, (freeDegree G M u : ℝ) * (↑(freeDegree G M u - 1):ℝ) *
        h (freeDegree G M u - 1) =
      ∑ u ∈ free M, ∑ v ∈ freeNeighbors G M u,
        (↑(freeDegree G M v - 1):ℝ) * h (freeDegree G M u - 1) := by
  let c (u : V) := (↑(freeDegree G M u - 1):ℝ)
  let a (u : V) := h (freeDegree G M u - 1)
  let f (u _ : V) := c u * a u
  let g (u v : V) := c v * a u
  let w (u v : V) := ((freeDegree G M v : ℝ) - (freeDegree G M u : ℝ)) * (a u - a v)
  have he : freeEdgeSum G M (fun u v => w u v + (f u v + f v u)) =
      freeEdgeSum G M (fun u v => g u v + g v u) := by
    unfold freeEdgeSum
    refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
    dsimp [w,f,g]
    rw [← next_real G M hu hv]
    simp only [c]
    ring
  rw [freeEdgeSum_add,freeEdgeSum_add,freeEdgeSum_add,
    freeEdgeSum_flip G M f,freeEdgeSum_flip G M g] at he
  have hf : freeEdgeSum G M f = ∑ u ∈ free M, (freeDegree G M u : ℝ) * c u * a u := by
    simp only [freeEdgeSum,f,Finset.sum_const,nsmul_eq_mul,freeDegree,mul_assoc]
  rw [hf] at he
  change (1/2:ℝ) * freeEdgeSum G M w + _ = freeEdgeSum G M g
  linarith

private theorem wedge_term (M : Finset (Sym2 V)) (h : ℕ → ℝ) {u v w : V}
    (hv : v ∈ freeNeighbors G M u) (hw : w ∈ (freeNeighbors G M v).erase u) :
    h (freeDegree G (insert s(v,w) M) u) = h (freeDegree G M u - 1) +
      (if G.Adj u w then h (freeDegree G M u - 2) - h (freeDegree G M u - 1) else 0) := by
  obtain ⟨hv,huv⟩ := (mem_freeNeighbors G).mp hv
  obtain ⟨hw,hvw⟩ := (mem_freeNeighbors G).mp (Finset.mem_of_mem_erase hw)
  have he := degree_two_insert G (u := u) (insertable_mk.mpr ⟨hvw,hv,hw⟩)
  by_cases huw : G.Adj u w
  · simp only [huv,huw,ite_true] at he
    have hg : freeDegree G (insert s(v,w) M) u = freeDegree G M u - 2 := by omega
    rw [hg]
    simp [huw]
  · simp only [huv,huw,ite_true,ite_false,add_zero] at he
    have hg : freeDegree G (insert s(v,w) M) u = freeDegree G M u - 1 := by omega
    rw [hg]
    simp [huw]

/-- Difference between the two matching-size tests is exactly the sum
of the two local discrepancies over the smaller matchings. -/
theorem deletionStatistic_slack {d t : ℕ} (hr : G.IsRegularOfDegree d) (h : ℕ → ℝ) :
    deletionStatistic G (t+1) (fun r => ((d:ℝ)-r)*h r) -
      deletionStatistic G t (fun r => (r:ℝ)*(↑(r-1):ℝ)*h (r-1)) =
      ∑ M : SizedMatching G t, graphSlack G M.1 h := by
  rw [deletionStatistic_expand G hr, deletionStatistic,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun M _ => ?_
  have hw :
      (∑ u ∈ free M.1, ∑ v ∈ freeNeighbors G M.1 u, ∑ w ∈ (freeNeighbors G M.1 v).erase u,
        h (freeDegree G (insert s(v,w) M.1) u)) =
      (∑ u ∈ free M.1, ∑ v ∈ freeNeighbors G M.1 u, ∑ _w ∈ (freeNeighbors G M.1 v).erase u,
        h (freeDegree G M.1 u - 1)) + wedgeCorrection G M.1 h := by
    simp only [wedgeCorrection,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v hv =>
      Finset.sum_congr rfl fun w hw => ?_
    exact wedge_term G M.1 h hv hw
  have hb : (∑ u ∈ free M.1, ∑ v ∈ freeNeighbors G M.1 u,
        ∑ _w ∈ (freeNeighbors G M.1 v).erase u, h (freeDegree G M.1 u - 1)) =
      ∑ u ∈ free M.1, ∑ v ∈ freeNeighbors G M.1 u,
        (↑(freeDegree G M.1 v - 1):ℝ) * h (freeDegree G M.1 u - 1) := by
    refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
    have he : u ∈ freeNeighbors G M.1 v :=
      (mem_freeNeighbors G).mpr ⟨hu,((mem_freeNeighbors G).mp hv).2.symm⟩
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem he,freeDegree]
    rfl
  rw [hw,hb,← degreeCorrection_eq G M.1 h,graphSlack]
  ring

end KiwiLean.R552
