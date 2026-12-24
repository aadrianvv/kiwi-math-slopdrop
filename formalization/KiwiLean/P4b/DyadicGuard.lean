import KiwiLean.P4b.DyadicGrid

/-! A deterministic continuous extension and a compact oscillation estimate. -/
namespace KiwiLean.P4b.Dyadic
open Filter Set
open scoped Topology
noncomputable section

def Guard (K : ℕ) (b c : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ n : ℕ, ∀ k ∈ zone K n, |f (point n (k+1)) - f (point n k)| ≤ c * b^n

def extension (f : ℝ → ℝ) (x : ℝ) : ℝ := limUnder atTop (fun n ↦ f (grid n x))

variable {K : ℕ} {b c : ℝ} {f : ℝ → ℝ} {x y : ℝ}

lemma Guard.next (hg : Guard K b c f) (hb : 0 ≤ b) (hb' : b < 1)
    (hc : 0 ≤ c) (hx : |x| ≤ K) (n : ℕ) :
    dist (f (grid n x)) (f (grid (n+1) x)) ≤ c * b^n := by
  rw [dist_comm,grid,grid,← point_step n (cell n x)]
  rcases cell_step n x with he | he
  · rw [he,dist_self]
    positivity
  have hm := zone_cell hx n
  have hi : 2 * cell n x ∈ zone K (n+1) := by
    rw [zone,Finset.mem_Icc] at hm ⊢
    rw [pow_succ]
    constructor <;> linarith [hm.1,hm.2]
  rw [he,Real.dist_eq]
  refine (hg _ _ hi).trans ?_
  rw [pow_succ,← mul_assoc]
  exact mul_le_of_le_one_right (by positivity) hb'.le

lemma Guard.near (hg : Guard K b c f) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hx : |x| ≤ K) (hy : |y| ≤ K) {n : ℕ} (h : dist x y < ((2:ℝ)^n)⁻¹) :
    dist (f (grid n x)) (f (grid n y)) ≤ c*b^n := by
  have he := cell_near h
  have he' := cell_near ((dist_comm y x).trans_lt h)
  rcases lt_trichotomy (cell n x) (cell n y) with hlt | heq | hgt
  · rw [grid,grid,show cell n y = cell n x + 1 by omega,dist_comm,Real.dist_eq]
    exact hg n _ (zone_cell hx n)
  · rw [grid,grid,heq,dist_self]; positivity
  · rw [grid,grid,show cell n x = cell n y + 1 by omega,Real.dist_eq]
    exact hg n _ (zone_cell hy n)

lemma Guard.limit (hg : Guard K b c f) (hb : 0 ≤ b) (hb' : b < 1)
    (hc : 0 ≤ c) (hx : |x| ≤ K) :
    Tendsto (fun n ↦ f (grid n x)) atTop (𝓝 (extension f x)) :=
  tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric b c hb' (hg.next hb hb' hc hx)))

lemma Guard.error (hg : Guard K b c f) (hb : 0 ≤ b) (hb' : b < 1)
    (hc : 0 ≤ c) (hx : |x| ≤ K) (n : ℕ) :
    dist (f (grid n x)) (extension f x) ≤ c*b^n/(1-b) :=
  dist_le_of_le_geometric_of_tendsto b c hb' (hg.next hb hb' hc hx) (hg.limit hb hb' hc hx) n

lemma Guard.continuousAt (hg : Guard K b c f) (hb : 0 ≤ b) (hb' : b < 1)
    (hc : 0 ≤ c) (hx : |x| < K) : ContinuousAt (extension f) x := by
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hb hb').const_mul c
  have hl := (((ht.div_const (1-b)).add ht).add (ht.div_const (1-b)))
  simp only [mul_zero,zero_div,zero_add] at hl
  obtain ⟨n,hn⟩ := (hl.eventually (gt_mem_nhds hε)).exists
  refine ⟨min (((2:ℝ)^n)⁻¹) (K-|x|),lt_min (by positivity) (sub_pos.mpr hx),?_⟩
  intro y hy
  obtain ⟨hnear,hsmall⟩ := lt_min_iff.mp hy
  have hy' : |y| ≤ K := by
    rw [Real.dist_eq] at hsmall
    linarith [abs_sub_abs_le_abs_sub y x]
  refine lt_of_le_of_lt ?_ hn
  calc
    _ ≤ dist (extension f y) (f (grid n y)) + dist (f (grid n y)) (f (grid n x)) +
        dist (f (grid n x)) (extension f x) := dist_triangle4 _ _ _ _
    _ ≤ _ := add_le_add (add_le_add ((dist_comm ..).trans_le (hg.error hb hb' hc hy' n))
      (hg.near hb hc hy' hx.le hnear)) (hg.error hb hb' hc hx.le n)

#print axioms Guard.continuousAt
end
end KiwiLean.P4b.Dyadic
