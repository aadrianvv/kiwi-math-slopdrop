import KiwiLean.R007.ExactPinnedCurveEnvelope
/-! Mesh-independent probability bound for Gaussian *residual* curves.
It remains valid after both area directions and the common positive
Gaussian direction have all been projected out. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Finset Set Matrix
open scoped ENNReal Topology RealInnerProductSpace
variable {Ω E:Type}[MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P]
    [NormedAddCommGroup E][InnerProductSpace ℝ E]
theorem true_record_l1 (J:E→ₗᵢ[ℝ]Lp ℝ 2 P)(u:E):(∫w,|J u w| ∂P)≤‖u‖:=by
  let F:=J u
  change (∫w,‖F w‖ ∂P)≤‖u‖
  calc _ = (eLpNorm F 1 P).toReal :=by rw [eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable F),integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable F)]
       _ ≤ (eLpNorm F 2 P).toReal :=ENNReal.toReal_mono (Lp.eLpNorm_ne_top F) (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))
       _ = ‖u‖:=by rw [←Lp.norm_def];exact J.norm_map _

theorem contraction_grid_escape (J:E→ₗᵢ[ℝ]Lp ℝ 2 P)(T:E→ₗ[ℝ]E)(con:∀u,‖T u‖≤‖u‖)
    (F:ℕ→E)(N:ℕ)(t:ℕ→ℝ)(B:ℝ)(lip:∀i<N,‖F (i+1)-F i‖≤B*(t (i+1)-t i))
    {R:ℝ}(rp:0<R):
    P.real {w|∃i:ℕ,i≤N ∧ R≤|J (T (F i)) w|}≤(‖F 0‖+B*(t N-t 0))/R:=by
  let X:=fun i:ℕ=>⇑(J (T (F i)))
  have ix(i:ℕ):Integrable (X i) P:=(Lp.memLp (J (T (F i)))).integrable (by norm_num)
  have st:(∫w,|X 0 w| ∂P)≤‖F 0‖:=(true_record_l1 J _).trans (con _)
  have inc(i:ℕ)(hi:i<N):(∫w,|X (i+1) w-X i w| ∂P)≤B*(t (i+1)-t i):=by
    apply (actual_gaussian_abs_increment J _ _).trans
    change ‖T (F (i+1))-T (F i)‖≤_
    rw [←map_sub];exact (con _).trans (lip i hi)
  obtain ⟨V,I,bound,avg⟩:=finite_grid_variation P X ix N t _ B st inc
  have nn(w):0≤V w:=(abs_nonneg _).trans (bound w 0 (Nat.zero_le _))
  have sub:{w|∃i:ℕ,i≤N ∧ R≤|J (T (F i)) w|}⊆{w|R≤V w}:=by
    rintro w ⟨i,hi,hr⟩;exact hr.trans (bound w i hi)
  have K:=mul_meas_ge_le_integral_of_nonneg (μ:=P) (ae_of_all _ nn) I R
  apply (le_div_iff₀ rp).mpr
  rw[mul_comm]
  exact ((mul_le_mul_of_nonneg_left (measureReal_mono sub) rp.le).trans K).trans avg
#print axioms contraction_grid_escape
end KiwiLean.R007.BlockFourier.MacroBridge

