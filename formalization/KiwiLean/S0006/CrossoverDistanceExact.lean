import KiwiLean.S0006.CrossoverMassElementary
import KiwiLean.S0006.CrossoverDistancePhysical
import KiwiLean.S0006.CrossoverNearestBasic
import KiwiLean.S0006.DimensionEndpoint
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.SpecificLimits.Basic

/-! The exact uniform near-critical distance estimates in the original
Euclidean hourglass. Combining the independent sharp annulus bounds and
normalization gives the full deterministic Θ(κ^(5/2)) part of the crossover. -/
namespace KiwiLean.S0006
open Set MeasureTheory MeasureTheory.Measure Metric WithLp
open scoped ENNReal symmDiff

noncomputable def crossUpperMassConstant : ℝ := Real.exp 100*Real.sqrt Real.pi

lemma crossUpperMassConstant_pos : 0<crossUpperMassConstant := by
  unfold crossUpperMassConstant
  positivity

noncomputable def crossRelativeLowerConstant : ℝ := 1/(240*crossUpperMassConstant)
noncomputable def crossRelativeUpperConstant : ℝ := 64*Real.exp 8/(3/4)

theorem crossRelativeConstants_pos : 0<crossRelativeLowerConstant ∧ 0<crossRelativeUpperConstant := by
  have := crossUpperMassConstant_pos
  constructor
  · unfold crossRelativeLowerConstant; positivity
  · unfold crossRelativeUpperConstant; positivity

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- Sharp deterministic relative distance of the original near-critical
hourglass, with independent absolute constants. κ²√κ is κ^(5/2). -/
theorem crossover_relative_distance_exact
    (n : ℕ) (hn : 100≤n) (hd : Module.finrank ℝ F=n-1)
    (κ : ℝ) (hκ : 0<κ) (hκ1 : κ≤1) :
    (∀ D : Set (WithLp 2 (ℝ × F)), Convex ℝ D →
      ENNReal.ofReal ((crossRelativeLowerConstant*(κ^2*Real.sqrt κ))*
        (volume : Measure (WithLp 2 (ℝ × F))).real (crossAmbientBody (F:=F) ((1/2+κ/Real.sqrt (n:ℝ))))) ≤
        volume (crossAmbientBody (F:=F) ((1/2+κ/Real.sqrt (n:ℝ))) ∆ D)) ∧
    (volume : Measure (WithLp 2 (ℝ × F))) (crossAmbientBody (F:=F) (1/2+κ/Real.sqrt (n:ℝ)) ∆
        convexHull ℝ (crossAmbientBody (F:=F) (1/2+κ/Real.sqrt (n:ℝ)))) ≤
      ENNReal.ofReal ((crossRelativeUpperConstant*(κ^2*Real.sqrt κ))*
        (volume : Measure (WithLp 2 (ℝ × F))).real (crossAmbientBody (F:=F) (1/2+κ/Real.sqrt (n:ℝ)))) := by
  let α : ℝ := 1/2+κ/Real.sqrt (n:ℝ)
  let T := crossAmbientBody (F:=F) α
  have ha : 0≤α := by dsimp [α]; positivity
  have hlo := crossMass_lower (F:=F) n hn hd κ hκ hκ1
  have hhi := crossMass_upper (F:=F) n hn hd κ hκ hκ1
  have hvol := (WithLp.volume_preserving_toLp ℝ F).measure_preimage_emb
    (MeasurableEquiv.toLp 2 (ℝ × F)).measurableEmbedding T
  change volume ((toLp 2) ⁻¹' crossAmbientBody (F:=F) α)=volume T at hvol
  rw [crossAmbient_preimage α ha] at hvol
  have hvolreal : (volume : Measure (ℝ × F)).real (crossOriginalProduct F α)=
      (volume : Measure (WithLp 2 (ℝ × F))).real T := by simp only [measureReal_def,hvol]
  change _ ≤ volume.real (crossOriginalProduct F α) at hlo
  change volume.real (crossOriginalProduct F α) ≤ _ at hhi
  rw [hvolreal] at hlo hhi
  have hpos := crossUpperMassConstant_pos
  obtain ⟨hl,hu⟩ := crossover_relative_distance_euclidean_from_mass_bounds
    n hn hd κ (3/4) crossUpperMassConstant hκ hκ1 (by norm_num) hpos hlo hhi
  constructor
  · intro D hD
    have hh := hl D hD
    change ENNReal.ofReal ((crossRelativeLowerConstant*(κ^2*Real.sqrt κ))*volume.real T) ≤ volume (T ∆ D)
    rw [show crossRelativeLowerConstant*(κ^2*Real.sqrt κ)=κ^2*Real.sqrt κ/(240*crossUpperMassConstant) by unfold crossRelativeLowerConstant; ring]
    exact hh
  · obtain ⟨D,_,hHull,hfin,hh⟩ := hu
    subst D
    change volume (T ∆ convexHull ℝ T) ≤ _
    rw [←ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal hh

/-- The order term is literally κ^(5/2), matching the crossover statement. -/
lemma crossOrder_rpow (κ : ℝ) (hκ : 0<κ) :
    κ^2*Real.sqrt κ=κ^(5/2:ℝ) := by
  rw [Real.sqrt_eq_rpow,←Real.rpow_natCast,←Real.rpow_add hκ]
  norm_num

/-- Substitution κ=λ·x in the two near-full-dimensional regimes. -/
lemma crossOrder_scaling (lam x : ℝ) (hLam : 0≤lam) :
    (lam*x)^2*Real.sqrt (lam*x)=(lam^2*Real.sqrt lam)*(x^2*Real.sqrt x) := by
  rw [mul_pow,Real.sqrt_mul hLam]
  ring

end KiwiLean.S0006
#print axioms KiwiLean.S0006.crossover_relative_distance_exact

namespace KiwiLean.S0006
open Set MeasureTheory MeasureTheory.Measure Metric WithLp
open scoped ENNReal symmDiff InnerProductSpace

/-- Sharp uniform relative distance to all convex sets for the original
near-critical hourglass in literal ℝⁿ, for any unit axis. -/
theorem crossover_nearest_distance_euclidean (n : ℕ) (hn : 100≤n)
    (e : EuclideanSpace ℝ (Fin n)) (he : ‖e‖=1) (κ : ℝ) (hκ : 0<κ) (hκ1 : κ≤1) :
    let T := crossAxisBody e (1/2+κ/Real.sqrt (n:ℝ))
    crossRelativeLowerConstant * κ^(5/2:ℝ) ≤ crossNearestDistance T ∧
      crossNearestDistance T ≤ crossRelativeUpperConstant * κ^(5/2:ℝ) := by
  let α : ℝ := 1/2+κ/Real.sqrt n
  let v := axis (TransverseSpace n)
  let U := crossAmbientBody (F:=TransverseSpace n) α
  have hv : ‖v‖=1 := axis_unit
  let J₀ : AmbientSpace n ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    ((stdOrthonormalBasis ℝ (AmbientSpace n)).reindex (finCongr (dimension_ambient n (by omega)))).repr
  let J := J₀.trans (ℝ ∙ (J₀ v-e))ᗮ.reflection
  have hJ : J v=e := Submodule.reflection_sub ((J₀.norm_map v).trans (hv.trans he.symm))
  have hImg : J '' U=crossAxisBody e α := by
    change J '' crossAxisBody v α = _
    rw [crossAxisBody_image,hJ]
  have hD := crossNearest_isometry J U
  rw [hImg] at hD
  obtain ⟨hl,hu⟩ := crossover_relative_distance_exact n hn (dimension_transverse n) κ hκ hκ1
  have hP := crossMass_lower (F:=TransverseSpace n) n hn (dimension_transverse n) κ hκ hκ1
  have hvol := (WithLp.volume_preserving_toLp ℝ (TransverseSpace n)).measure_preimage_emb
    (MeasurableEquiv.toLp 2 (ℝ × TransverseSpace n)).measurableEmbedding U
  change volume ((toLp 2) ⁻¹' crossAmbientBody (F:=TransverseSpace n) α)=volume U at hvol
  rw [crossAmbient_preimage α (by dsimp [α]; positivity)] at hvol
  have hmass : 0<volume.real U := by
    have hb : 0 < (volume : Measure (TransverseSpace n)).real (closedBall 0 1) :=
      ENNReal.toReal_pos (measure_closedBall_pos volume _ zero_lt_one).ne' (isCompact_closedBall _ _).measure_lt_top.ne
    have hn' : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    rw [measureReal_def,←hvol]
    exact (show 0<(3/4:ℝ)*(volume.real (closedBall (0:TransverseSpace n) 1)/Real.sqrt (Real.sqrt (n:ℝ))) by positivity).trans_le hP
  obtain ⟨hlo,hhi⟩ := crossNearest_bounds (K:=U)
    (show 0≤crossRelativeLowerConstant*(κ^2*Real.sqrt κ) from mul_nonneg crossRelativeConstants_pos.1.le (by positivity))
    (show 0≤crossRelativeUpperConstant*(κ^2*Real.sqrt κ) from mul_nonneg crossRelativeConstants_pos.2.le (by positivity)) hmass hl hu
  change _ ≤ crossNearestDistance (crossAxisBody e α) ∧ crossNearestDistance (crossAxisBody e α) ≤ _
  simpa only [hD,←crossOrder_rpow κ hκ] using And.intro hlo hhi

/-- In particular, use the literal i-th Euclidean coordinate (including i=0,
which is x₁ in the manuscript). No basis is hidden in the body definition. -/
theorem crossover_nearest_distance_coordinate (n : ℕ) (hn : 100≤n) (i : Fin n)
    (κ : ℝ) (hκ : 0<κ) (hκ1 : κ≤1) :
    let T := {x : EuclideanSpace ℝ (Fin n) | ‖x‖-(1/2+κ/Real.sqrt (n:ℝ))*(x i)^2/‖x‖≤1}
    crossRelativeLowerConstant * κ^(5/2:ℝ) ≤ crossNearestDistance T ∧
      crossNearestDistance T ≤ crossRelativeUpperConstant * κ^(5/2:ℝ) := by
  have he := (EuclideanSpace.orthonormal_single (ι:=Fin n) (𝕜:=ℝ)).norm_eq_one i
  simpa [crossAxisBody,paramGauge,EuclideanSpace.inner_single_left] using
    crossover_nearest_distance_euclidean n hn (EuclideanSpace.single i (1:ℝ)) he κ hκ hκ1

end KiwiLean.S0006
#print axioms KiwiLean.S0006.crossover_nearest_distance_euclidean

/-! The two near-full-dimensional distance rates, literally as Big-Theta
of the nearest-convex relative volume distance of the Euclidean hourglass. -/
namespace KiwiLean.S0006
open Filter Asymptotics
open scoped Topology Asymptotics

/-- At fixed λ>0 the distance is Θ(xₙ^(5/2)) whenever xₙ → 0 through
eventually positive values. Axis choices are arbitrary in each ℝⁿ. -/
theorem crossover_nearest_distance_theta (lam : ℝ) (hlam : 0<lam)
    (x : ℕ → ℝ) (hx : Tendsto x atTop (𝓝 0)) (hpos : ∀ᶠ n in atTop, 0<x n)
    (e : (n : ℕ) → EuclideanSpace ℝ (Fin n)) (he : ∀ᶠ n in atTop, ‖e n‖=1) :
    (fun n : ℕ => crossNearestDistance (crossAxisBody (e n) (1/2+(lam*x n)/Real.sqrt n)))
      =Θ[atTop] (fun n : ℕ => (x n)^(5/2:ℝ)) := by
  let L := crossRelativeLowerConstant * lam^(5/2:ℝ)
  let U := crossRelativeUpperConstant * lam^(5/2:ℝ)
  have hL : 0<L := mul_pos crossRelativeConstants_pos.1 (Real.rpow_pos_of_pos hlam _)
  have hμ : Tendsto (fun n => lam*x n) atTop (𝓝 0) := by simpa using hx.const_mul lam
  have heu : ∀ᶠ n in atTop, lam*x n≤1 := (hμ.eventually_lt_const zero_lt_one).mono (fun _ h => h.le)
  let D := fun n : ℕ => crossNearestDistance (crossAxisBody (e n) (1/2+(lam*x n)/Real.sqrt n))
  let X := fun n : ℕ => (x n)^(5/2:ℝ)
  have hbound : ∀ᶠ n in atTop, (L*X n≤D n ∧ D n≤U*X n) ∧ 0≤X n ∧ 0≤D n := by
    filter_upwards [eventually_ge_atTop (100:ℕ),he,hpos,heu] with n hn hen hxn hμn
    obtain ⟨ha,hb⟩ := crossover_nearest_distance_euclidean n hn (e n) hen (lam*x n) (mul_pos hlam hxn) hμn
    rw [Real.mul_rpow hlam.le hxn.le,←mul_assoc] at ha hb
    have hl : L*X n≤D n := ha
    have hX : 0≤X n := Real.rpow_nonneg hxn.le _
    exact ⟨⟨hl,hb⟩,hX,(mul_nonneg hL.le hX).trans hl⟩
  change D =Θ[atTop] X
  constructor
  · apply IsBigO.of_bound U
    filter_upwards [hbound] with n h
    simpa only [Real.norm_eq_abs,abs_of_nonneg h.2.2,abs_of_nonneg h.2.1] using h.1.2
  · apply IsBigO.of_bound L⁻¹
    filter_upwards [hbound] with n h
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg h.2.1,abs_of_nonneg h.2.2,inv_mul_eq_div]
    exact (le_div_iff₀ hL).mpr (by simpa only [mul_comm] using h.1.1)

/-- Vanishing fractional codimension d/n, including d→∞: the distance
to the nearest convex set is Θ_λ((d/n)^(5/2)). No growth condition on d
except eventual positivity and d/n→0 is needed for this deterministic fact. -/
theorem crossover_distance_vanishing_codimension (lam : ℝ) (hlam : 0<lam)
    (d : ℕ → ℕ) (hd : ∀ᶠ n in atTop, 0<d n)
    (hfrac : Tendsto (fun n : ℕ => (d n:ℝ)/n) atTop (𝓝 0))
    (e : (n : ℕ) → EuclideanSpace ℝ (Fin n)) (he : ∀ᶠ n in atTop, ‖e n‖=1) :
    (fun n : ℕ => crossNearestDistance (crossAxisBody (e n) (1/2+(lam*((d n:ℝ)/n))/Real.sqrt n)))
      =Θ[atTop] (fun n : ℕ => ((d n:ℝ)/n)^(5/2:ℝ)) := by
  apply crossover_nearest_distance_theta lam hlam _ hfrac _ e he
  filter_upwards [hd,eventually_gt_atTop (0:ℕ)] with n hd hn
  exact div_pos (by exact_mod_cast hd) (by exact_mod_cast hn)

/-- Fixed-codimension tuning κₙ=λ/n: the distance to the nearest convex
set is Θ_λ(n^(-5/2)) in the literal standard Euclidean volume. -/
theorem crossover_distance_fixed_codimension (lam : ℝ) (hlam : 0<lam)
    (e : (n : ℕ) → EuclideanSpace ℝ (Fin n)) (he : ∀ᶠ n in atTop, ‖e n‖=1) :
    (fun n : ℕ => crossNearestDistance (crossAxisBody (e n) (1/2+(lam/n)/Real.sqrt n)))
      =Θ[atTop] (fun n : ℕ => (n:ℝ)^(-(5/2):ℝ)) := by
  have hpos : ∀ᶠ n : ℕ in atTop, 0<1/(n:ℝ) := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    positivity
  have h := crossover_nearest_distance_theta lam hlam (fun n : ℕ => 1/(n:ℝ))
    tendsto_one_div_atTop_nhds_zero_nat hpos e he
  simpa only [one_div,Real.rpow_neg_eq_inv_rpow,div_eq_mul_inv,one_mul] using h

end KiwiLean.S0006
#print axioms KiwiLean.S0006.crossover_distance_vanishing_codimension
#print axioms KiwiLean.S0006.crossover_distance_fixed_codimension

#print axioms KiwiLean.S0006.crossover_nearest_distance_coordinate
#print axioms KiwiLean.S0006.crossover_nearest_distance_theta
