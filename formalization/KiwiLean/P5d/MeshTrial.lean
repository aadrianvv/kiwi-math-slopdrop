import KiwiLean.P5d.CellFrame
import KiwiLean.P5d.MeshRecovery
import KiwiLean.P5d.GridWord
import KiwiLean.P5d.GapCertificate
import KiwiLean.P5d.GaussianExcursion

/-! A successful finite grid certificate gives a measurable path
event carrying a separated chain of entire closed cells. Consecutive
cells cannot both occur, as their shared endpoint would be strictly
below itself in the first coordinate. -/
namespace KiwiLean.P5d.Tree
open Finset MeasureTheory
noncomputable section

variable {d m K i j k : ℕ} {u : ℝ} {f : WalkPath d}

def Good (f : WalkPath d) (N K : ℕ) :=
  ∃ t : ℕ → ℕ, (∀ i < K, t i < N) ∧ ∀ i j, i < j → j < K → Apart f N (t i) (t j)

def trial (m K : ℕ) (u : ℝ) : Set (WalkPath d) :=
  meshSample m ⁻¹' meshGap m K (14*u) \ badMesh m (6*u)

theorem trial_measurable (m K : ℕ) (u : ℝ) :
    MeasurableSet (trial (d := d) m K u) :=
  ((meshGap_open _ _ _).measurableSet.preimage
    (meshSample_continuous m).measurable).diff (badMesh_open _ _).measurableSet

private theorem apart_of_gap (hd : 0 < d) (hu : 0 < u)
    (hs : margin (m+1) ≤ u) (hx : f ∉ badMesh m (6*u)) (hi : i < j) (hj : j < m+1)
    (h : GapStep (14*u) (starts (m+1) f i) (starts (m+1) f j)) :
    Apart f (m+1) i j := by
  have hh (x : ↥unitInterval) (h₁ : x ∈ cell (m+1) i)
      (y : ↥unitInterval) (h₂ : y ∈ cell (m+1) j) : ∀ r, f x r + margin (m+1) < f y r := by
    intro r
    have hl := (dist_le_pi_dist _ _ r).trans (starts_near hx (hi.trans hj) h₁)
    have hr := (dist_le_pi_dist _ _ r).trans (starts_near hx hj h₂)
    rw [Real.dist_eq,abs_le] at hl hr
    linarith only [hl.1,hr.2,h r,hu,hs]
  refine ⟨?_,hh⟩
  by_contra hn
  have he : i+1 = j := by omega
  have hl := blockTime_cell (Nat.succ_pos m) ⟨i,hi.trans hj⟩ 1
  have hr := blockTime_cell (Nat.succ_pos m) ⟨j,hj⟩ 0
  rw [blockTime_one] at hl
  change boundary (m+1) (i+1) ∈ cell (m+1) i at hl
  rw [he] at hl
  rw [blockTime_zero] at hr
  exact (not_lt_of_ge (le_add_of_nonneg_right (margin_nonneg _))) (hh _ hl _ hr ⟨0,hd⟩)

theorem trial_good (hd : 0 < d) (hu : 0 < u) (hs' : margin (m+1) ≤ u) (hf : f ∈ trial m K u) :
    Good f (m+1) K := by
  let X := extendWord (meshSample m f)
  obtain ⟨s,hs,hc,he⟩ := chain_attained (GapStep (14*u)) (m+1) X
  have hk : K ≤ s.card := by rw [he]; exact hf.1
  let e := s.orderEmbOfFin (k := s.card) rfl
  let t (i : ℕ) := if hi : i < s.card then e ⟨i,hi⟩ else 0
  have ht (i : ℕ) (hi : i < K) : t i ∈ s := by
    unfold t
    rw [dite_eq_left (hi.trans_le hk)]
    exact s.orderEmbOfFin_mem rfl _
  have hb (i : ℕ) (hi : i < K) := mem_range.mp (hs (ht i hi))
  refine ⟨t,hb,?_⟩
  intro i j hij hj
  have hi := hij.trans hj
  have hij' : t i < t j := by
    unfold t
    rw [dite_eq_left (hi.trans_le hk),dite_eq_left (hj.trans_le hk)]
    exact e.strictMono hij
  refine apart_of_gap hd hu hs' hf.2 hij' (hb j hj) ?_
  rw [starts_eq_mesh _ _ (hb i hi),starts_eq_mesh _ _ (hb j hj)]
  exact hc _ (ht i hi) _ (ht j hj) hij'

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {X : Ω → ℕ → VectorD d} {B : ProbabilityMeasure (WalkPath d)}

theorem trial_mass (h : WalkIID X (P : Measure Ω))
    (hB : BrownianMesh X (P : Measure Ω) B) (hm : m+1 = 2^k)
    (hu : 0 < u) (hv : 2*traceVariance X (P : Measure Ω) ≤ ((m:ℝ)+1)*u^2)
    (hg : 1/16 < gapSurplus B m K u) :
    1/16 ≤ (B : Measure (WalkPath d)).real (trial m K u) := by
  have ho := h.brownian_oscillation hB hm hu hv
  have hs : meshSample (d := d) m ⁻¹' meshGap m K (14*u) ⊆
      trial m K u ∪ badMesh m (6*u) := by
    intro f hf
    by_cases hb : f ∈ badMesh m (6*u)
    · exact Or.inr hb
    · exact Or.inl ⟨hf,hb⟩
  have hh := (measureReal_mono (μ := (B : Measure (WalkPath d))) hs
    (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  unfold gapSurplus at hg
  rw [meshLaw_real _ _ (meshGap_open _ _ _).measurableSet] at hg
  linarith only [hg,hh,ho]

#print axioms trial_good
#print axioms trial_mass
end
end KiwiLean.P5d.Tree
