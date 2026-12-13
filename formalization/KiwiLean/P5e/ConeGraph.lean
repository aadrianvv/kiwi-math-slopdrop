import KiwiLean.P5e.ConeLineage
import KiwiLean.P5e.GraphCover

/-! The final charge is on the original (isotropic) planar law.
Only the geometric graph comparison uses compressed coordinates. -/
namespace KiwiLean.P5e.Squash
open KiwiLean.P5e.Pieces
open MeasureTheory ProbabilityTheory KiwiLean.P5d Visits Spatial Real Filter Metric
open scoped ENNReal NNReal
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {d : ℕ}
    {X : Ω → ℕ → VectorD d} {B : ProbabilityMeasure (WalkPath d)}
    (m : ℕ) (A : VectorD d →L[ℝ] Plane)
    (H : BrownianMesh X μ B)
    (h : (B : Measure (WalkPath d)).map (endpoint A) = planar 1)

include H h

theorem graph_charge :
    ∃ R : ℕ, 1 < R ∧ (∃ d : ℕ, R = 2^d) ∧ ∃ a < log (R:ℝ), ∃ b < log (R:ℝ),
      ∀ᵐ w ∂(B : Measure (WalkPath d)), ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ᶠ n : ℕ in atTop,
        ∀ U : Set ℝ, eligible (squashed m A) w U →
          ∃ (sparse : Finset ℕ) (cover : Finset Plane),
            ((sparse.card:ℝ) ≤ C * exp (a*n)) ∧ ((cover.card:ℝ) ≤ D * exp (b*n)) ∧
            timeCells (R^n) U ⊆ sparse ∪ cover.biUnion (fun p ↦ occupied (R^n) p (project A w)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (regular m A H h)
  obtain ⟨l,hl⟩ := pow_unbounded_of_one_lt (max N 32) (by decide : (1:ℕ) < 2)
  let r := 2^l
  have hr : 32 ≤ r := (le_max_right _ _).trans hl.le
  have hp : N ≤ r^2 := (show N ≤ r from (le_max_left _ _).trans hl.le).trans (by nlinarith)
  have hl' : 0 < l := Nat.pos_of_ne_zero fun hz ↦ by
    simp [r,hz] at hr
  have hr' : 1 < r^2 := by nlinarith
  obtain ⟨hn,ε,M,hε,_,ho⟩ := hN _ hp
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (12*M) (by norm_num : (1:ℝ) < 2)
  obtain ⟨δ,hδ,hu,rule⟩ := rule_exists (Nat.zero_lt_of_lt hr') hε
    (by positivity : (0:ℝ) < 2^k)
  obtain ⟨a,ha,hs⟩ := Calendar.sparse_exponent hr
  obtain ⟨b,hb,hc⟩ := Tile.cover (show 0 < l*2 by omega)
    (show r^2 = 2^(l*2) by rw [pow_mul]) hδ hu (le_refl 1) k
  refine ⟨r^2,hr',⟨l*2,by rw [pow_mul]⟩,a,ha,b,hb,?_⟩
  filter_upwards [ho] with w hw
  obtain ⟨D,hD,hd⟩ := hc (mag (squashed m A) w)
  refine ⟨1,D*2^m,zero_lt_one,by positivity,?_⟩
  filter_upwards [hw,hd] with n he ht
  rintro _ ⟨E,f,rfl,hf⟩
  obtain ⟨V,hV,hv⟩ := ht (abscissa (squashed m A) w '' E) f hf.1
  obtain ⟨W,hW,hw'⟩ := cover_family m ((r^2)^n) V (project A w)
  refine ⟨Calendar.sparse r n E,W,by rw [one_mul]; exact hs n E,?_,?_⟩
  · have hh : (W.card:ℝ) ≤ (V.card:ℝ)*2^m := by exact_mod_cast hW
    exact hh.trans ((mul_le_mul_of_nonneg_right hV (by positivity : 0 ≤ (2:ℝ)^m)).trans_eq (by ring))
  · exact (Calendar.inclusion (squashed m A) hr rule hk.le hf he hv).trans
      (Finset.union_subset_union (Finset.Subset.refl _) hw')

theorem graph_cells :
    ∃ R : ℕ, 1 < R ∧ (∃ d : ℕ, R = 2^d) ∧ ∃ c < log (R:ℝ), ∀ᵐ w ∂(B : Measure (WalkPath d)),
      ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
        ∀ U : Set ℝ, eligible (squashed m A) w U → ((timeCells (R^n) U).card:ℝ) ≤ K * exp (c*n) := by
  obtain ⟨R,hR,hdy,_,ha,_,hb,he⟩ := graph_charge m A H h
  exact ⟨R,hR,hdy,Visits.PlanarLaw.join_charge (projected_law A H h) hR ha hb (eligible (squashed m A)) he⟩

theorem graph_cover :
    ∃ α : ℝ, 0 ≤ α ∧ α < 1/2 ∧ ∀ᵐ w ∂(B : Measure (WalkPath d)),
      ∀ U : Set ℝ, eligible (squashed m A) w U →
      ∃ C : ℝ, 0 ≤ C ∧ ∃ η : ℝ≥0, 0 < η ∧ ∀ ε : ℝ≥0, 0 < ε → ε < η →
        (coveringNumber ε U : ℝ≥0∞) ≤ ENNReal.ofReal (C * ((ε:ℝ)⁻¹)^α) := by
  obtain ⟨R,hR,_,_,ha,_,hb,he⟩ := graph_charge m A H h
  exact Visits.PlanarLaw.join_cover (projected_law A H h) hR ha hb (eligible (squashed m A))
    (eligible_unit (squashed m A)) he

#print axioms graph_cells
#print axioms graph_cover
end
end KiwiLean.P5e.Squash