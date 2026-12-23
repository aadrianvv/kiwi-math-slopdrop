import KiwiLean.S0006.DimensionEndpoint
import KiwiLean.S0006.SaturatedDistance
import KiwiLean.S0006.SaturatedFailure
import KiwiLean.S0006.SaturatedParameters
import KiwiLean.S0006.Dec23TupleEndpoint

/-! Full proportional-dimensional obstruction, using a bounded analytic
polynomial latitude perturbation instead of the original near-critical
hourglass. All measures are actual Euclidean volume; the vector family is
sampled iid from its normalized restriction. -/
namespace KiwiLean.S0006
open KiwiLean.S0006.Proportional
open scoped ENNReal symmDiff InnerProductSpace
open Set MeasureTheory MeasureTheory.Measure Metric WithLp

/-- For each fixed proportional fraction γ<1, an analytic starbody exists
for all sufficiently large n, at fixed positive distance from convexity,
yet its sampled linear/affine sections (and all subsets' sections) fail
convexity with probability at most 2^(-n). -/
theorem proportional_euclidean_counterexample (γ : ℝ) (hγ : 0<γ) (hγ' : γ<1) :
    ∃ c : ℝ, 0<c ∧ ∃ N : ℕ, ∀ n≥N,
      ∃ (e : EuclideanSpace ℝ (Fin n)) (T : Set (EuclideanSpace ℝ (Fin n))),
        ‖e‖=1 ∧ IsCompact T ∧
        (0 < (volume : Measure (EuclideanSpace ℝ (Fin n))) T ∧ volume T < ⊤) ∧
        (∀ x, x∈T ↔ -x∈T) ∧ StarConvex ℝ (0:EuclideanSpace ℝ (Fin n)) T ∧
        (∃ r : sphere (0:EuclideanSpace ℝ (Fin n)) 1 → ℝ, Continuous r ∧
          (∀ u, 0<r u) ∧ ∀ (u : sphere (0:EuclideanSpace ℝ (Fin n)) 1) (t : ℝ), 0≤t →
            (t • (u : EuclideanSpace ℝ (Fin n))∈T ↔ t≤r u)) ∧
        (∃ U : Set (EuclideanSpace ℝ (Fin n)), ∃ f : EuclideanSpace ℝ (Fin n) → ℝ,
          IsOpen U ∧ frontier T=U ∩ f ⁻¹' ({0}:Set ℝ) ∧
          ∀ x∈frontier T, AnalyticAt ℝ f x ∧ Function.Surjective (fderiv ℝ f x)) ∧
        (∀ D : Set (EuclideanSpace ℝ (Fin n)), Convex ℝ D → ENNReal.ofReal (c*volume.real T) ≤ volume (T ∆ D)) ∧
        IsProbabilityMeasure (uniformIn T) ∧
        ∀ k : ℕ, (k:ℝ)≤γ*n →
          Measure.pi (fun _ : Fin k => uniformIn T) (proportionalFailure (k:=k) T) ≤ ENNReal.ofReal ((1/2:ℝ)^n) := by
  obtain ⟨J,N,hJ,η,δ,α,hδdef,hδ,hδ',hηdef,hη,hη',hαdef,hα,hα',hpar⟩ := sat_proportional_parameters γ hγ hγ'
  let c := η^3*Real.sqrt η/192
  have hc : 0<c := by dsimp [c]; positivity
  refine ⟨c,hc,N,?_⟩
  intro n hn
  obtain ⟨hn2,hkpar,hε,hbudget⟩ := hpar n hn
  have hn1 : 1≤n := by omega
  have hdim := dimension_ambient n hn1
  have hd : Module.finrank ℝ (TransverseSpace n)=n-1 := dimension_transverse n
  let J' : AmbientSpace n ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    ((stdOrthonormalBasis ℝ (AmbientSpace n)).reindex (finCongr hdim)).repr
  let v := axis (TransverseSpace n)
  have hv : ‖v‖=1 := axis_unit
  let e := J' v
  have he : ‖e‖=1 := (J'.norm_map v).trans hv
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := ⟨⟨e,0,by intro h; rw [h,norm_zero] at he; norm_num at he⟩⟩
  let m := 2*n
  have hm : 0<m := by dsimp [m]; omega
  have ha : 0≤α := by linarith
  let T := satBody α m e
  have hcompact := satBody_compact α ha m hm hε e he
  have hinner := satBody_ball_subset α ha m e he
  have houter := satBody_subset_outer α ha m hε e he
  have hpos : 0<volume T := (ball_mass_pos (E:=EuclideanSpace ℝ (Fin n)) 1 zero_lt_one).trans_le (measure_mono hinner)
  have hfin : volume T < ⊤ := hcompact.measure_lt_top
  refine ⟨e,T,he,hcompact,⟨hpos,hfin⟩,satBody_symmetric α m e,satBody_star α m e,
    ⟨satRadius α m e,satRadius_continuous α ha m hε e he,satRadius_pos α ha m hε e he,satBody_radial α ha m hε e he⟩,
    ⟨{0}ᶜ,satBoundaryPoly α m e,satBody_analytic α ha m hm hε e he⟩,?_,?_,?_⟩
  · intro D hD
    apply satBody_distance_isometry J' α c m v _ hD
    intro D' hD'
    have hh := sat_ambient_distance (F:=TransverseSpace n) hη hη' hn2 hd hD'
    simpa [c,m,hαdef] using hh
  · constructor
    simp [uniformIn,ENNReal.inv_mul_cancel hpos.ne' hfin.ne]
  · intro k hk
    obtain ⟨hkn,hJ'⟩ := hkpar k hk
    have hJ'' : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) ≤ J*(Module.finrank ℝ (EuclideanSpace ℝ (Fin n))-k) := by simpa only [finrank_euclideanSpace_fin] using hJ'
    have hh := iid_body_nearEvent_half J k m ha hα' hm (by dsimp [m]; omega) hε hJ'' hinner houter e he
    rw [←hδdef,finrank_euclideanSpace_fin] at hh
    exact (measure_mono (proportionalFailure_subset α ha δ hδ hδ' m k hm hbudget e he)).trans hh

end KiwiLean.S0006
#print axioms KiwiLean.S0006.proportional_euclidean_counterexample
