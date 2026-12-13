import KiwiLean.P5a.LatticeAtoms

/-! A finite word, used well inside an interval, has a fixed positive
chance to be read without ending the crossing. This is a one-sided use
of the killed-walk comparison and needs no nonlattice local limit. -/
namespace KiwiLean.P5a.Crossing.Dual.LatticeHit
open MeasureTheory Set Local
noncomputable section

def Shift (π : Measure Proposal) (a : ℝ) : Prop :=
  ∃ (B c : ℝ) (m : ℕ), 0 < B ∧ 0 < c ∧ c ≤ 1 ∧
    ∀ (R : ℝ) (f : ℝ → ℝ), Test f → ∀ z, |z| + B ≤ R/2 → ∀ n : ℕ,
      c * land π R n f (z+a) ≤ land π R (m+n) f z

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]
  {π : Measure Proposal} {a b d V m : ℝ}

theorem shift_zero (π : Measure Proposal) : Shift π 0 := by
  refine ⟨1,1,0,one_pos,one_pos,le_rfl,?_⟩
  intro R f hf z _ n
  simp

theorem Shift.plus (ha : Shift π a) (hb : Shift π b) : Shift π (a+b) := by
  obtain ⟨A,u,i,hA,hu,hu',ha⟩ := ha
  obtain ⟨B,v,j,hB,hv,hv',hb⟩ := hb
  refine ⟨A+B+|a|,u*v,i+j,by positivity,mul_pos hu hv,
    (mul_le_of_le_one_left hv.le hu').trans hv',?_⟩
  intro R f hf z hz n
  have hx : |z| + A ≤ R/2 := by linarith [abs_nonneg a]
  have hy : |z+a| + B ≤ R/2 := by linarith [abs_add_le z a]
  rw [← add_assoc z a b,mul_assoc,Nat.add_assoc]
  exact (mul_le_mul_of_nonneg_left (hb R f hf (z+a) hy n) hu.le).trans
    (ha R f hf z hx (j+n))

theorem discount_radius (hm : 0 < m) (hv : 0 ≤ V) (a : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ L, B ≤ L → 1/2 ≤ discount V m L a := by
  let t := 2 * V * |a| / m
  have ht : 0 ≤ t := by unfold t; positivity
  refine ⟨√t+1,by positivity,?_⟩
  intro L hL
  have hL' : 0 < L := by linarith [Real.sqrt_nonneg t]
  have hs : t ≤ L^2 := by
    calc
      _ = (√t)^2 := (Real.sq_sqrt ht).symm
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) _
  have hx := (div_le_iff₀ hm).mp hs
  unfold discount
  refine le_trans ?_ (le_max_left _ _)
  field_simp
  linarith

theorem atom_shift [IsProbabilityMeasure π] (hp : ∀ᵐ p ∂π, live p)
    (hm : 0 < m) (hv : 0 ≤ V)
    (hi : ∀ L : ℝ, 0 < L → Interior μ π (discount V m L) L)
    (ha : 0 < μ.real {a}) : Shift π a := by
  obtain ⟨B,hB,hq⟩ := discount_radius hm hv a
  refine ⟨B,μ.real {a}/2,1,hB,half_pos ha,by linarith [show μ.real {a} ≤ 1 from
    measureReal_le_one],?_⟩
  intro R f hf z hz n
  have hL : B ≤ R/2 := by linarith [abs_nonneg z]
  have hr : 0 < R/2 := hB.trans_le hL
  have hx : |z| < R := by linarith
  have h₀ := abs_le.mp (show |z| ≤ R/2 by linarith)
  have hs := (land_test hp hf R n).shift z
  have he := vanishing π R n f z
  rw [Nat.add_comm 1 n,land,ite_eq_left hx]
  refine le_trans ?_ (hi _ hr (edges R z) (by change R/2 ≤ R+z; linarith [h₀.1])
    (by change R/2 ≤ R-z; linarith [h₀.2]) _ hs he.1 he.2)
  have hh := (discount_test hv hm hr).mul hs
  have h := integral_mono
    ((integrable_const ((1/2:ℝ)*land π R n f (z+a)) (μ := μ)).indicator
      (measurableSet_singleton a)) (hh.int (μ := μ)) (fun y ↦ by
      by_cases hy : y ∈ ({a} : Set ℝ)
      · rw [indicator_of_mem hy]
        rw [mem_singleton_iff.mp hy]
        exact mul_le_mul_of_nonneg_right (hq _ hL) (hs.2 a).1
      · rw [indicator_of_notMem hy]
        exact (hh.2 y).1)
  rw [integral_indicator_const _ (measurableSet_singleton a),smul_eq_mul] at h
  exact le_trans (le_of_eq (by ring)) h

theorem word_shift [IsProbabilityMeasure π] (hp : ∀ᵐ p ∂π, live p)
    (hm : 0 < m) (hv : 0 ≤ V)
    (hi : ∀ L : ℝ, 0 < L → Interior μ π (discount V m L) L)
    (ha : Reach (atoms μ d) a) : Shift π a := by
  induction ha with
  | zero => exact shift_zero _
  | step hx _ ih => exact (atom_shift hp hm hv hi hx.2).plus ih

#print axioms word_shift
end
end KiwiLean.P5a.Crossing.Dual.LatticeHit
