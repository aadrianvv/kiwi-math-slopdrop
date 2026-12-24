import KiwiLean.P5d.CoveringMinkowski
import KiwiLean.P5d.CellCover
import KiwiLean.P5d.ExponentUpper

/-! Any dyadic cell-count exponent is an upper bound on the ordinary
upper Minkowski dimension at arbitrary radii. One picks an actual point
of the set in every occupied cell at the next finer dyadic scale. -/
namespace KiwiLean.P5d
open MeasureTheory Filter Metric Real Finset
open scoped ENNReal NNReal Classical
noncomputable section

variable {N d : ℕ} {S : Set (↥unitInterval)} {f : WalkPath d} {γ b : ℝ} {ε : ℝ≥0}

theorem coveringNumber_le_occupied (hN : 0 < N) (hε : 1/(N:ℝ) ≤ (ε:ℝ)) :
    (coveringNumber ε S : ℝ≥0∞) ≤ (occupied N S).card := by
  have he (i : ↥(occupied N S)) : ∃ t ∈ S, t ∈ cell N i.val :=
    (mem_filter.mp i.property).2
  choose p hp hc using he
  let C := univ.image p
  have hs : (C : Set (↥unitInterval)) ⊆ S := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact hp i
  have hv : IsCover ε S (C : Set (↥unitInterval)) := by
    intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (occupied_cover hN S hx)
    refine ⟨p i,mem_image.mpr ⟨i,mem_univ _,rfl⟩,?_⟩
    change edist x (p i) ≤ (ε:ℝ≥0∞)
    rw [edist_dist,← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal ((cell_dist hN hi (hc i)).trans hε)
  have hl : (coveringNumber ε S : ℝ≥0∞) ≤ (C.card:ℝ≥0∞) := by
    simpa only [Set.encard_coe_eq_coe_finsetCard,ENat.toENNReal_coe] using
      ENat.toENNReal_mono (hv.coveringNumber_le_encard hs)
  have hh : C.card ≤ (occupied N S).card := by
    simpa only [card_univ,Fintype.card_coe] using
      (card_image_le (s := univ) (f := p))
  exact hl.trans (Nat.cast_le.mpr hh)

theorem polynomialCover_of_cells (hb : 0 ≤ b)
    (h : ∀ᶠ n : ℕ in atTop, ((occupied (2^n) S).card:ℝ) ≤ ((2:ℝ)^n)^b) :
    PolynomialCover S b := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp h
  let η : ℝ≥0 := ⟨((2:ℝ)^M)⁻¹,by positivity⟩
  have hη : 0 < η := by change (0:ℝ) < ((2:ℝ)^M)⁻¹; positivity
  refine ⟨(2:ℝ)^b,by positivity,η,hη,?_⟩
  intro ε hε hε'
  have he : 0 < (ε:ℝ) := by exact_mod_cast hε
  have hq : (2:ℝ)^M < (ε:ℝ)⁻¹ := (lt_inv_comm₀ (by positivity) he).mpr hε'
  have ho : 1 ≤ (ε:ℝ)⁻¹ := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans hq.le
  obtain ⟨n,hl,hu⟩ := exists_nat_pow_near ho (by norm_num : (1:ℝ) < 2)
  have hn := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp (hq.trans hu)
  have hu' : 1/(↑((2:ℕ)^(n+1)):ℝ) ≤ (ε:ℝ) := by
    rw [one_div,Nat.cast_pow,Nat.cast_ofNat]
    exact ((inv_lt_comm₀ (by positivity) he).mpr hu).le
  have hl' : (2:ℝ)^(n+1) ≤ 2*(ε:ℝ)⁻¹ := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left hl (by norm_num)
  refine (coveringNumber_le_occupied (S := S) (N := (2:ℕ)^(n+1)) (by positivity) hu').trans ?_
  rw [← ENNReal.ofReal_natCast,← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity)]
  exact ENNReal.ofReal_le_ofReal ((hM (n+1) hn.le).trans (rpow_le_rpow (by positivity) hl' hb))

theorem upperMinkowski_le_of_cells
    (h : ∀ b : ℝ, γ < b → ∀ᶠ n : ℕ in atTop,
      ((occupied (2^n) S).card:ℝ) ≤ ((2:ℝ)^n)^b) :
    upperMinkowski S ≤ ENNReal.ofReal γ := by
  by_contra! hlt
  obtain ⟨r,hr,hr'⟩ := exists_between hlt
  have he := ENNReal.ofReal_toReal (ne_of_lt (hr'.trans_le le_top))
  have hg : γ < r.toReal := by
    by_contra! hh
    exact hr.not_ge (he.symm.trans_le (ENNReal.ofReal_le_ofReal hh))
  have hu := (polynomialCover_of_cells ENNReal.toReal_nonneg
    (h _ hg)).upperMinkowski_le ENNReal.toReal_nonneg
  exact hr'.not_ge (hu.trans_eq he)

theorem upperMinkowski_le_of_cell_rate (h : MonotoneOn f S)
    (hr : RateUpper (fun m ↦ (dyadic m f:ℝ)) γ) :
    upperMinkowski S ≤ ENNReal.ofReal γ := by
  refine upperMinkowski_le_of_cells (fun b hb ↦ ?_)
  filter_upwards [hr b hb,eventually_gt_atTop 0] with n hh hn
  have hp : 0 < (2:ℕ)^n := by positivity
  have hu := (logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2)
    (Nat.cast_pos.mpr (count_pos hp f))).mp ((div_le_iff₀ (by positivity : 0 < (n:ℝ))).mp hh.le)
  rw [mul_comm b,rpow_mul (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast] at hu
  exact (Nat.cast_le.mpr (occupied_le hp h)).trans hu

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℕ → VectorD d} {B : ProbabilityMeasure (WalkPath d)}

theorem BrownianMesh.ae_upperMinkowski (hB : BrownianMesh X μ B) :
    ∀ᵐ f : WalkPath d ∂(B : Measure (WalkPath d)), ∀ S : Set (↥unitInterval),
      MonotoneOn f S → dimH S ≤ upperMinkowski S ∧
        upperMinkowski S ≤ ENNReal.ofReal (gamma B) := by
  have hu : RateUpper (a B) (gamma B) := fun _ hc ↦ hB.exponent.eventually_lt_const hc
  have he := ae_geometric_upper (Z := fun n ↦ count (2^n))
    (fun n ↦ hB.cell_geometric (by positivity)) (a_ge_one B)
    (fun _ f ↦ count_pos (by positivity) f) hu
  filter_upwards [he] with f hf
  exact fun S h ↦ ⟨dimH_le_upperMinkowski S,upperMinkowski_le_of_cell_rate h hf⟩

#print axioms polynomialCover_of_cells
#print axioms BrownianMesh.ae_upperMinkowski
end
end KiwiLean.P5d