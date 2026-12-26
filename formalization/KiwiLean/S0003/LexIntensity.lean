import KiwiLean.S0003.CubeLattice
import KiwiLean.S0003.SiteResolution

/-! Lexicographic representative intensity. Enlarging the cube
first gives the bound for every pitch. Refining the pitch first
gives the matching limit, since surface cost is negligible. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
namespace Arrangement

lemma side_mass {c : ℝ} (cp : 0 < c) :
    Tendsto (fun L => c * sideCount c L / L) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (side_ratio (-c)) tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with L l
    rw [←sub_eq_add_neg]
    exact div_le_div_of_nonneg_right (sideCount_bounds cp).1 l.le
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L l
  exact (div_le_one l).mpr (sideCount_bounds cp).2

variable {Θ : Type*} [TopologicalSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [SecondCountableTopology Θ] [CompactSpace Θ] (ν : Measure Θ) [IsProbabilityMeasure ν]
    {d : ℕ} (F : Θ → Form d)

variable (C : Continuous F) {β : ℝ} (bp : 0 ≤ β)
include C bp

theorem lex_bound {c : ℝ} (cp : 0 < c) :
    0 ≤ lexChance ν F β c / c^d ∧ lexChance ν F β c / c^d ≤ cellDensity ν F β := by
  have K : ∀ x, Continuous (fun t => F t x) := fun x => C.clm_apply continuous_const
  refine ⟨div_nonneg (noHit_nonneg ν F K bp _) (by positivity),?_⟩
  obtain ⟨D,p,b⟩ := forms_bound F C
  have H := ((side_mass cp).pow d).mul_const (lexChance ν F β c / c^d)
  have J := (lower_ratio d β D).add_const (cellDensity ν F β)
  rw [one_pow,one_mul] at H
  rw [zero_add] at J
  apply le_of_tendsto_of_tendsto H J
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L l
  have G := div_le_div_of_nonneg_right (cube_upper ν F C bp p b cp l) (pow_pos l d).le
  rw [add_div,mul_div_cancel_left₀ _ (pow_pos l d).ne'] at G
  convert G using 1
  rw [div_pow,mul_pow]
  field_simp

lemma lex_lower (dp : 0 < d) {a : ℝ} (lt : a < cellDensity ν F β) :
    ∀ᶠ c in 𝓝[>] 0, a < lexChance ν F β c / c^d := by
  obtain ⟨D,p,b⟩ := forms_bound F C
  let Γ := cellDensity ν F β
  let N := Fintype.card (Face d)
  let A (L : ℝ) := N * faceCharge d β D Γ L
  have H : ∀ᶠ L in atTop, A L / L^d < Γ - a :=
    (charge_ratio dp β D Γ N).eventually (gt_mem_nhds (sub_pos.mpr lt))
  obtain ⟨L,h,l⟩ := (H.and (eventually_gt_atTop (0:ℝ))).exists
  have K : ∀ x, Continuous (fun t => F t x) := fun x => C.clm_apply continuous_const
  let T := D*(L+1)
  have tp : 0 < T := by unfold T;positivity
  have g : ∀ θ, ∀ x ∈ cube d L, |F θ x| ≤ T :=
    fun θ _ hx => proj_bound F p b (cube_bound l.le hx) θ
  have V := (window_intensity ν F K bp tp (Q := cube d L) (rect_sigma (rectangle_open _ _))
    (rectangle_open _ _) (rectangle_convex _ _) g).1
  rw [cube_volume l.le] at V
  have G : A L + L^d * a < expectedCells ν F β T (cube d L) := by
    apply lt_of_lt_of_le _ V
    change A L + L^d * a < L^d * Γ
    linarith [(div_lt_iff₀ (pow_pos l d)).mp h]
  have J := Filter.Tendsto.eventually_lt
    (((grid_mass d l).mul_const a).const_add (A L))
    ((grid_scans d L).expected ν F K bp tp) G
  filter_upwards [J,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds l)] with c hc cp cl
  have R := hc.trans_le (cube_lower ν F C bp p b cp l cl)
  have W := lt_of_add_lt_add_left R
  rw [lt_div_iff₀ (pow_pos (show 0 < c from cp) d)]
  have U : (0:ℝ) ≤ (labels d c L).card := by positivity
  exact lt_of_mul_lt_mul_left (by convert W using 1;ring) U

theorem lex_limit (dp : 0 < d) :
    Tendsto (fun c => lexChance ν F β c / c^d) (𝓝[>] 0) (𝓝 (cellDensity ν F β)) := by
  refine tendsto_order.mpr ⟨fun _ h => lex_lower ν F C bp dp h,fun a h => ?_⟩
  filter_upwards [self_mem_nhdsWithin] with c cp
  exact lt_of_le_of_lt (lex_bound ν F C bp cp).2 h

end Arrangement
end KiwiLean.S0003
