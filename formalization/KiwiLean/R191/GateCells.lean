import KiwiLean.R191.GateChart
import KiwiLean.R191.GatePack

/-! # Positive-mass gate and tip cells in a normalized cap chart

Contract the entire cap around each designated center, by the same
dimension-only factor. This supplies compact cells of identical mass.
Disjointness follows from a single separated chart coordinate for every
pair; no Euclidean roundness assumption enters.
-/
set_option autoImplicit false

open MeasureTheory AffineMap Set

noncomputable section
namespace KiwiLean.R191

variable {d : ℕ} {K C : Set (Ambient d)}

def gateMass (d : ℕ) : ℝ := 2 * (gateRadius d / 20)^d

theorem gateMass_pos (d : ℕ) : 0 < gateMass d := by
  have := gateRadius_pos d
  unfold gateMass
  positivity

private def gateCell (C : Set (Ambient d)) (x : Ambient d) : Set (Ambient d) :=
  homothety x (gateRadius d / 20) '' C

private theorem gateCell_measurable (hC : IsCompact C) (x : Ambient d) :
    MeasurableSet (gateCell C x) :=
  (hC.image (AffineMap.continuous_of_finiteDimensional _)).measurableSet

private theorem gateCell_subset (hc : Convex ℝ C) {x : Ambient d} (hx : x ∈ C) :
    gateCell C x ⊆ C := by
  rintro _ ⟨z,hz,rfl⟩
  rw [homothety_eq_lineMap]
  exact hc.lineMap_mem hx hz ⟨by linarith [gateRadius_pos d],
    by linarith [gateRadius_le d,gateGap_small d]⟩

private theorem gateCell_close (q : GateChart K C) {x : Ambient d} (hx : x ∈ C) :
    ∀ z ∈ gateCell C x, ∀ i, |q.q i z - q.q i x| ≤ gateRadius d := by
  rintro _ ⟨z,hz,rfl⟩ i
  rw [homothety_eq_lineMap,affine_eval_line,
    show (1 - gateRadius d / 20) * q.q i x + gateRadius d / 20 * q.q i z - q.q i x =
      gateRadius d / 20 * (q.q i z - q.q i x) by ring, abs_mul,
    abs_of_pos (div_pos (gateRadius_pos d) (by norm_num : (0:ℝ) < 20))]
  have h : |q.q i z - q.q i x| ≤ 20 := by
    refine (abs_sub _ _).trans ?_
    linarith [q.bounded z hz i,q.bounded x hx i]
  exact (mul_le_mul_of_nonneg_left h (by linarith [gateRadius_pos d] :
    0 ≤ gateRadius d / 20)).trans_eq (by ring)

private theorem gateCell_disjoint (q : GateChart K C) {x y : Ambient d}
    (hx : x ∈ C) (hy : y ∈ C) (i : Option (Fin d))
    (hgap : gateGap d ≤ |q.q i x - q.q i y|) :
    Disjoint (gateCell C x) (gateCell C y) := by
  apply Set.disjoint_left.mpr
  intro z hz hz'
  have hu := abs_le.mp (gateCell_close q hx z hz i)
  have hv := abs_le.mp (gateCell_close q hy z hz' i)
  have h : |q.q i x - q.q i y| < gateGap d := by
    rw [abs_lt]
    constructor <;> linarith [hu.1,hu.2,hv.1,hv.2,gateGap_pos d,gateRadius_le d]
  exact h.not_ge hgap

/-- All d+1 gates and both alternative tips have the required uniform
mass and their chart coordinates obey the prescribed perturbation bound. -/
theorem GateChart.exists_pack (q : GateChart K C) (hK : IsCompact K) (hc : Convex ℝ C)
    (hC : IsCompact C) (hsub : C ⊆ K) {n : ℝ} (hn : 0 < n) (hm : volume.real C = 2/n) :
    ∃ P : GatePack (volume.restrict K) C d (gateMass d/n),
      (∀ j, ∀ z ∈ P.gate j, ∀ i, |q.q i z - q.q i (q.p j)| ≤ gateRadius d) ∧
      (∀ z ∈ P.plus, ∀ i, |q.q i z - q.q i q.x| ≤ gateRadius d) ∧
      (∀ z ∈ P.minus, ∀ i, |q.q i z - q.q i q.y| ≤ gateRadius d) := by
  have hm' (x : Ambient d) (hx : x ∈ C) :
      gateMass d / n ≤ (volume.restrict K).real (gateCell C x) := by
    have hs := (gateCell_subset hc hx).trans hsub
    rw [measureReal_restrict_apply (gateCell_measurable (hK.of_isClosed_subset hC.isClosed hsub) x),
      inter_eq_left.mpr hs,gateCell,volumeReal_homothety _ _ (by linarith [gateRadius_pos d]),
      hm,gateMass]
    exact le_of_eq (by field_simp)
  have hgg : Pairwise (fun i j => Disjoint (gateCell C (q.p i)) (gateCell C (q.p j))) := by
    intro i j hij
    apply gateCell_disjoint q (q.p_mem i) (q.p_mem j) i
    simp only [q.values,ite_true,hij,ite_false,sub_zero,abs_one]
    linarith [gateGap_small d]
  have hpg (i) : Disjoint (gateCell C q.x) (gateCell C (q.p i)) := by
    apply gateCell_disjoint q q.x_mem (q.p_mem i) none
    refine le_trans ?_ (neg_le_abs _)
    rw [q.above,q.values]
    split <;> linarith
  have hmg (i) : Disjoint (gateCell C q.y) (gateCell C (q.p i)) := by
    apply gateCell_disjoint q q.y_mem (q.p_mem i) none
    rw [q.below,q.values]
    split
    · exact le_trans (by linarith [gateGap_small d]) (neg_le_abs _)
    · simpa only [sub_zero] using le_abs_self (gateGap d)
  have hpm : Disjoint (gateCell C q.x) (gateCell C q.y) := by
    apply gateCell_disjoint q q.x_mem q.y_mem none
    rw [q.above,q.below]
    exact le_trans (by linarith [gateGap_pos d]) (neg_le_abs _)
  let P : GatePack (volume.restrict K) C d (gateMass d / n) :=
    ⟨fun i => gateCell C (q.p i),gateCell C q.x,gateCell C q.y,
      hC.measurableSet,fun _ => gateCell_measurable hC _,gateCell_measurable hC _,
      gateCell_measurable hC _,fun i => gateCell_subset hc (q.p_mem i),
      gateCell_subset hc q.x_mem,gateCell_subset hc q.y_mem,hgg,hpg,hmg,hpm,
      fun i => hm' _ (q.p_mem i),hm' _ q.x_mem,hm' _ q.y_mem⟩
  exact ⟨P,fun i => gateCell_close q (q.p_mem i),gateCell_close q q.x_mem,
    gateCell_close q q.y_mem⟩

end KiwiLean.R191
end

