import KiwiLean.R007.ExactRankedOnePart
import KiwiLean.R007.AllPairedCharge
import KiwiLean.R007.TieEquivalent

/-! Terminal conversion of the exact one- and two-size raw numerator
limits to the uniform probabilities in the original ranked statement.
Both size prices are literal; the diagonal tie is accounted for, and
the graphical/comparability ratio uses even n, not an independence
assertion about successful comparisons. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.PartitionSmooth
open MeasureTheory ProbabilityTheory Filter Real Switch SideCLT BlockFourier Set
open scoped ENNReal Topology

def orderedRaw (q:Tilt)(n:ℕ):ℝ :=
  ((boltzLaw q).prod (boltzLaw q)).real (pairAtSize n)

theorem ordered_raw_identity (q:Tilt)(n:ℕ):
    (orderedProbability n).toReal =
      orderedRaw q n/((boltzLaw q).real (atArea n))^2:=by
  have E : orderedProbability n =
      ((boltzLaw q) (atArea n))⁻¹*(((boltzLaw q) (atArea n))⁻¹*
        ((boltzLaw q).prod (boltzLaw q)) (pairAtSize n)) := by
    rw [comparison_conditional_probability q n,ProbabilityTheory.cond,
      Measure.prod_smul_left,Measure.prod_smul_right,
      Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul,
      Measure.prod_restrict,Measure.restrict_apply MeasurableSet.of_discrete]
    have F:{z:DurfeeCode×DurfeeCode|testPair z} ∩ (atArea n ×ˢ atArea n)=pairAtSize n:=by
      ext z;change (testPair z ∧ (z.1.area=n ∧ z.2.area=n)) ↔ (_ ∧ _)
      constructor
      · rintro ⟨h,hh⟩;exact ⟨hh,(pair_array_comparison z.1 z.2 (hh.1.trans hh.2.symm)).mpr h⟩
      · rintro ⟨hh,h⟩;exact ⟨(pair_array_comparison z.1 z.2 (hh.1.trans hh.2.symm)).mp h,hh⟩
    rw [F]
  rw [E,ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_inv]
  change ((boltzLaw q).real (atArea n))⁻¹*
    (((boltzLaw q).real (atArea n))⁻¹*orderedRaw q n)=_
  ring

theorem two_partition_price_to_uniform (θ c:ℝ)
    (H:Tendsto (fun n=>(temperature n)^(2*θ)*(originalScale n)^2*
        orderedRaw (originalTilt n) n) atTop (𝓝 (c*normalizerPrice^2))) :
    Tendsto (fun n:ℕ=>(n:ℝ)^θ*(orderedProbability n).toReal) atTop
      (𝓝 (continuumArea b^θ*c)):=by
  have N : 0<normalizerPrice:=SideCLT.normalizer_pos
  have D := original_exact_size_price.pow 2
  have E := H.div D (pow_ne_zero _ N.ne')
  rw [show c*normalizerPrice^2/normalizerPrice^2=c by field_simp [N.ne']] at E
  have F := E.const_mul (continuumArea b^θ)
  apply F.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have P : 0 < originalScale n := scale_pos_of_integer n
  have A : 0 < (boltzLaw (originalTilt n)).real (atArea n) := by
    rw [actual_area_count]
    exact div_pos (mul_pos (total_pos n) (pow_pos (originalTilt n).property.1 _))
       (KiwiLean.R007.normalizer_pos _)
  have W := true_temperature_power n hn (2*θ)
  rw [show (2*θ)/2=θ by ring] at W
  rw [W,ordered_raw_identity]
  simp only [Pi.div_apply]
  field_simp [P.ne',A.ne']

theorem ratio_from_equivalents (θ G C:ℝ) (Gp:0<G)
    (hg:Tendsto (fun n:ℕ=>((2*n:ℕ):ℝ)^(θ/2)*(graphicalProbability (2*n)).toReal)
      atTop (𝓝 G))
    (hc:Tendsto (fun n:ℕ=>(n:ℝ)^θ*(comparableProbability n).toReal) atTop (𝓝 C)):
    Tendsto (fun n:ℕ=>(comparableProbability (2*n)).toReal/
      ((graphicalProbability (2*n)).toReal)^2) atTop (𝓝 (C/G^2)):=by
  have twice:Tendsto (fun n:ℕ=>2*n) atTop atTop:=by
    apply tendsto_atTop.mpr;intro b;filter_upwards [eventually_ge_atTop b] with n hn;omega
  have W := (hc.comp twice).div (hg.pow 2) (pow_ne_zero _ Gp.ne')
  apply W.congr'
  have nz := hg.eventually_ne Gp.ne'
  filter_upwards [eventually_gt_atTop 0,nz] with n hn nz
  have X : 0 < ((2*n:ℕ):ℝ) := by exact_mod_cast (show 0<2*n by omega)
  have xp : ((2*n:ℕ):ℝ)^(θ/2)≠0 := (Real.rpow_pos_of_pos X _).ne'
  have yp : (graphicalProbability (2*n)).toReal≠0 := (mul_ne_zero_iff.mp nz).2
  change (((2*n:ℕ):ℝ)^θ*(comparableProbability (2*n)).toReal)/
    ((((2*n:ℕ):ℝ)^(θ/2)*(graphicalProbability (2*n)).toReal)^2)=_
  rw [mul_pow,←Real.rpow_natCast,←Real.rpow_mul X.le]
  rw [show (θ/2)*((2:ℕ):ℝ)=θ by norm_num]
  field_simp [(Real.rpow_pos_of_pos X θ).ne',yp]

theorem ranked_leading_constants_from_priced_limits (θ c d:ℝ) (cp:0<c)(dp:0<d)
    (single:Tendsto (fun n=>(temperature n)^θ*originalScale n*
        ((boltzLaw (originalTilt n)).real (allCuts n (fun _=>0))+
          (boltzLaw (originalTilt n)).real (allCuts (n+1) (fun _=>0)))) atTop
        (𝓝 ((2*c)*normalizerPrice)))
    (paired:Tendsto (fun n=>(temperature n)^(2*θ)*(originalScale n)^2*
        orderedRaw (originalTilt n) n) atTop (𝓝 (d*normalizerPrice^2))):
    ∃ G C:ℝ,0<G ∧ 0<C ∧
      Tendsto (fun n:ℕ=>((2*n:ℕ):ℝ)^(θ/2)*(graphicalProbability (2*n)).toReal)
        atTop (𝓝 G) ∧
      Tendsto (fun n:ℕ=>(n:ℝ)^(θ/2)*(conjugateProbability n).toReal) atTop (𝓝 G) ∧
      Tendsto (fun n:ℕ=>(n:ℝ)^θ*(comparableProbability n).toReal) atTop (𝓝 C) ∧
      Tendsto (fun n:ℕ=>(comparableProbability (2*n)).toReal/
        ((graphicalProbability (2*n)).toReal)^2) atTop (𝓝 (C/G^2)) ∧
      Tendsto (fun n:ℕ=>(graphicalProbability (2*n)).toReal/
        (conjugateProbability (2*n)).toReal) atTop (𝓝 1) := by
  let G := continuumArea b^(θ/2)*c
  let C := 2*(continuumArea b^θ*d)
  have Gp : 0<G := mul_pos (Real.rpow_pos_of_pos continuum_area_at_center_pos _) cp
  have Cpos : 0<C := mul_pos (by norm_num) (mul_pos
    (Real.rpow_pos_of_pos continuum_area_at_center_pos _) dp)
  obtain ⟨hconj,hgraph⟩ := genuine_pooled_to_first_two θ c single
  have hcomp := ordered_to_comparable θ _ (two_partition_price_to_uniform θ d paired)
  exact ⟨G,C,Gp,Cpos,hgraph,hconj,hcomp,ratio_from_equivalents θ G C Gp hgraph hcomp,
    graphical_among_conjugate⟩

#print axioms ranked_leading_constants_from_priced_limits
end KiwiLean.R007.PartitionSmooth
