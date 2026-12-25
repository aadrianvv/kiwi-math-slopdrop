import Mathlib.Analysis.Complex.ExponentialBounds
import KiwiLean.R007.OrdinarySplitSpaceFloor
import KiwiLean.R007.FiniteReferencePrefactor

/-! The retained error from the actual original Gibbs construction pays
the strictly positive central-to-all comparison. The continuous hard
wall is the same countably monitored event up to a null set. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open KiwiLean.R007.BlockApprox KiwiLean.R007.BlockFourier KiwiLean.R007.Switch.Low
open KiwiLean.R007.Switch
open scoped ENNReal NNReal Topology ProbabilityTheory MeasureTheory

theorem retained_grid_to_continuous_floor
    {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P]
    (J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P)(law:∀ u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (E η:ℝ)(ep:0<E)(ηp:0<η)
    (X:ℕ→Type)[∀m,MeasurableSpace (X m)](V:∀m,Measure (X m))[∀m,IsProbabilityMeasure (V m)]
    (S:∀{m:ℕ},0<m→∀{M:ℝ}(mp:0<M),(m:ℝ)≤M→
      let T:=log ((m:ℝ)+1)
      1≤T→
      ∃F:((Ω×Ω)×X m)→ArrayPair m,
        MeasurePreserving F ((P.prod P).prod (V m)) (pairLaw (boltzTilt M mp) m) ∧
        let Aq:={z:Ω|∀q:ℚ,J (interior T (grid T q)) z≤0}
        (((P.restrict Aq).prod P).prod (V m)).real
          (integerCouplingBad m η E (actualUnscaledSign M F)
            (fun y z=>J (interior T (log y)) z.1.1))≤(1/4)*P.real Aq):
    ∃ L:ℕ, ∃ c:ℝ,0<c ∧ ∀ {m:ℕ}(_hm:0<m)(_large:L*(2*L)≤m)
    {M:ℝ}(mp:0<M)(_hM:(m:ℝ)≤M)(U:ℝ→Ω→ℝ)
    (_meas:∀ t,Measurable (U t))(_cont:∀ z,Continuous (fun t=>U t z))
    (_rep:∀ t∈Icc 0 (log ((m:ℝ)+1)),J (interior (log ((m:ℝ)+1)) t)=ᵐ[P] U t),
      c*P.real {z|∀t∈Icc 0 (log ((m:ℝ)+1)),U t z≤0}≤BlockFourier.Temperature.signPrice mp m:=by
  obtain ⟨L,c,cp,Flo⟩:=split_sampler_floor law E η ep ηp
  refine ⟨max L 2,c,cp,?_⟩
  intro m hm large M mp hM U meas cont rep
  let T:=log ((m:ℝ)+1)
  have T0:0≤T:=log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg m))
  have oldlarge:L*(2*L)≤m:= (Nat.mul_le_mul (le_max_left L 2) (Nat.mul_le_mul_left 2 (le_max_left L 2))).trans large
  have m8:8≤m:= (Nat.mul_le_mul (le_max_right L 2) (Nat.mul_le_mul_left 2 (le_max_right L 2))).trans large
  have m8r:(8:ℝ)≤m:=by exact_mod_cast m8
  have expOne:exp (1:ℝ)≤(m:ℝ)+1:=Real.exp_one_lt_three.le.trans (by linarith)
  have tOne:1≤T:=(le_log_iff_exp_le (by positivity)).mpr expOne
  let A:={z:Ω|∀t∈Icc 0 T,U t z≤0}
  let Aq:={z:Ω|∀q:ℚ,J (interior T (grid T q)) z≤0}
  have eqA:Aq=ᵐ[P] A:=by
    filter_upwards [ae_all_iff.mpr (fun q:ℚ=>rep (grid T q) (grid_mem T0 q))] with z h
    apply propext
    exact (forall_congr' (fun q=>by rw [h q])).trans (grid_test T0 (Y:=fun t=>U t z) (cont z))
  have ma:MeasurableSet A:=by
    have H:A={z:Ω|∀q:ℚ,U (grid T q) z≤0}:=by ext z;exact (grid_test T0 (Y:=fun t=>U t z) (cont z)).symm
    rw [H]
    rw [show {z:Ω|∀q:ℚ,U (grid T q) z≤0} = ⋂q:ℚ,{z:Ω|U (grid T q) z≤0} from by ext z;simp]
    exact MeasurableSet.iInter (fun q:ℚ=>measurableSet_le (meas (grid T q)) measurable_const)
  obtain ⟨F,lawF,Bq⟩:=S hm mp hM tOne
  let Q:=((P.restrict A).prod P).prod (V m)
  have PR:P.restrict Aq=P.restrict A:=Measure.restrict_congr_set eqA
  have RA:P.real Aq=P.real A:=congrArg ENNReal.toReal (measure_congr eqA)
  change (((P.restrict Aq).prod P).prod (V m)).real
    (integerCouplingBad m η E (actualUnscaledSign M F)
      (fun y z=>J (interior T (log y)) z.1.1))≤(1/4)*P.real Aq at Bq
  rw [PR,RA] at Bq
  have aeEq:∀ᵐ z ∂P,∀k:ℕ,1≤k→k≤m+1→J (interior T (log (k:ℝ))) z=U (log (k:ℝ)) z:=by
    apply ae_all_iff.mpr;intro k
    by_cases h:1≤k ∧ k≤m+1
    · have lo:1≤(k:ℝ):=by exact_mod_cast h.1
      have hi:(k:ℝ)≤(m:ℝ)+1:=by exact_mod_cast h.2
      filter_upwards [rep _ ⟨log_nonneg lo,log_le_log (by linarith) hi⟩] with z eq
      exact fun _ _=>eq
    · exact ae_of_all _ (fun _ h1 h2=>False.elim (h ⟨h1,h2⟩))
  have pr:MeasurePreserving (fun z:(Ω×Ω)×X m=>z.1.1) Q (P.restrict A):=
    measurePreserving_fst.comp measurePreserving_fst
  have eqBad:integerCouplingBad m η E (actualUnscaledSign M F)
      (fun y z=>J (interior T (log y)) z.1.1) =ᵐ[Q]
      integerCouplingBad m η E (actualUnscaledSign M F) (fun y z=>U (log y) z.1.1):=by
    filter_upwards [pr.quasiMeasurePreserving.ae (ae_restrict_of_ae aeEq)] with z eq
    apply propext;constructor
    · rintro ⟨k,h1,h2,h3⟩;exact ⟨k,h1,h2,by simpa only [eq k h1 h2] using h3⟩
    · rintro ⟨k,h1,h2,h3⟩;exact ⟨k,h1,h2,by simpa only [eq k h1 h2] using h3⟩
  have price:Q.real (integerCouplingBad m η E (actualUnscaledSign M F)
     (fun y z=>U (log y) z.1.1))≤(1/4)*P.real A:=by
    rw [←measureReal_congr eqBad]
    exact Bq
  exact Flo (V m) oldlarge mp hM F lawF U meas cont rep ma price

#print axioms retained_grid_to_continuous_floor
end KiwiLean.R007.Gaussian
