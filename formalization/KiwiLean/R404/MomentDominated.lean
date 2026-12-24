import KiwiLean.R404.MomentDistance
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # A two-mesh version of dominated convergence for ordered comparisons -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot
open scoped ENNReal NNReal Topology Classical

def leAcross (a b : ℕ → ℝ) : Prop :=
  Tendsto (fun p : ℕ × ℕ => max (a p.1 - b p.2) 0) atTop (𝓝 0)

theorem compare_across {a b : ℕ → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ p : ℕ × ℕ in atTop, a p.1 ≤ b p.2 + ε) :
    limsup (fun i => ENNReal.ofReal (a i)) atTop ≤
      liminf (fun i => ENNReal.ofReal (b i)) atTop := by
  apply ENNReal.le_of_forall_pos_le_add
  intro ε pos _
  have ep : 0 < (ε:ℝ) := by exact_mod_cast pos
  obtain ⟨⟨N,M⟩,ok⟩ := eventually_atTop.mp (h ε ep)
  have cut : ∀ᶠ j in atTop, limsup (fun i => ENNReal.ofReal (a i)) atTop ≤
      ENNReal.ofReal (b j) + ε := by
    filter_upwards [eventually_ge_atTop M] with j hj
    refine limsup_le_of_le (h:=?_)
    filter_upwards [eventually_ge_atTop N] with i hi
    have le : a i ≤ b j + ε := ok (i,j) ⟨hi,hj⟩
    exact (ENNReal.ofReal_le_ofReal le).trans (ENNReal.ofReal_add_le.trans_eq
      (by rw [ENNReal.ofReal_coe_nnreal]))
  apply tsub_le_iff_right.mp
  exact le_liminf_of_le (h:=cut.mono fun _ le => tsub_le_iff_right.mpr le)

theorem left_mesh : Tendsto Prod.fst (atTop : Filter (ℕ × ℕ)) atTop :=
  tendsto_atTop.mpr fun n => (eventually_ge_atTop (n,n)).mono fun _ h => h.1

theorem right_mesh : Tendsto Prod.snd (atTop : Filter (ℕ × ℕ)) atTop :=
  tendsto_atTop.mpr fun n => (eventually_ge_atTop (n,n)).mono fun _ h => h.2

theorem integral_across {X : Type*} [MeasureSpace X] {f g : ℕ → X → ℝ}
    (fm : ∀ i, Measurable (f i)) (gm : ∀ i, Measurable (g i))
    (fp : ∀ i x, 0 ≤ f i x) (gp : ∀ i x, 0 ≤ g i x)
    {H : X → ℝ} (int : Integrable H)
    (dom : ∀ᶠ i in atTop, ∀ x, f i x ≤ H x ∧ g i x ≤ H x)
    (pointwise : ∀ᵐ x, leAcross (fun i => f i x) (fun i => g i x)) :
    limsup (fun i => ENNReal.ofReal (∫ x, f i x)) atTop ≤
      liminf (fun i => ENNReal.ofReal (∫ x, g i x)) atTop := by
  let δ := fun (p : ℕ × ℕ) (x : X) => max (f p.1 x - g p.2 x) 0
  have meas (p : ℕ × ℕ) : Measurable (δ p) := ((fm _).sub (gm _)).max measurable_const
  have small (p : ℕ × ℕ) (x : X) : ‖δ p x‖ ≤ f p.1 x := by
    unfold δ
    rw [Real.norm_of_nonneg (le_max_right ..)]
    exact max_le (sub_le_self _ (gp ..)) (fp ..)
  have fst : Tendsto Prod.fst (atTop : Filter (ℕ × ℕ)) atTop := left_mesh
  have snd : Tendsto Prod.snd (atTop : Filter (ℕ × ℕ)) atTop := right_mesh
  have bound : ∀ᶠ p in atTop, ∀ᵐ x, ‖δ p x‖ ≤ H x := by
    filter_upwards [fst.eventually dom] with p h
    exact Eventually.of_forall fun x => (small p x).trans (h x).1
  have zero : Tendsto (fun p => ∫ x, δ p x) atTop (𝓝 0) := by
    have limit : ∀ᵐ x, Tendsto (fun p => δ p x) atTop (𝓝 ((fun _ : X => (0:ℝ)) x)) := pointwise
    simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence H
      (Eventually.of_forall fun p => (meas p).aestronglyMeasurable) bound int limit
  apply compare_across
  intro ε pos
  filter_upwards [zero.eventually_lt_const pos,fst.eventually dom,snd.eventually dom,bound]
    with p cost l r bd
  have fi : Integrable (f p.1) := int.mono' (fm _).aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (fp ..)];exact (l x).1)
  have gi : Integrable (g p.2) := int.mono' (gm _).aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (gp ..)];exact (r x).2)
  have di := int.mono' (meas p).aestronglyMeasurable bd
  have delta := integral_mono (fi.sub gi) di (fun _ => le_max_left ..)
  simp only [Pi.sub_apply] at delta
  rw [integral_sub fi gi] at delta
  exact sub_le_iff_le_add'.mp (delta.trans cost.le)

#print axioms integral_across
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
