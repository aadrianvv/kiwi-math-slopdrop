import KiwiLean.R033.AdaptiveSmallEnd
/-! Unconditioned discrete-coefficient small-end anti-concentration, with
no density or symmetry assumptions. If p is the probability that a pair
of independent coefficient draws has gap at least a, then the chance the
*attained minimum* on a compact physical test set lies in [-δ,δ] is at
most 4/(Np)+1/sqrt(m+1), for 2m ≤ Np/2 and 2δ<a d^(2N).
The estimate is uniform over the remaining continuous background. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open ProbabilityTheory MeasureTheory Filter Set Real
open scoped ENNReal
theorem iid_small_end_bound (ν:Measure ℝ) [IsProbabilityMeasure ν] (N m:ℕ) (hN:0<N)
    (B:ℝ→ℝ) (hB:Continuous B) (I:Set ℝ) (hI:IsCompact I) {a d δ:ℝ}
    (ha:0≤a) (hd:0≤d) (d1:d≤1) (sep:∀x∈I,d≤|x|) (ep:0≤δ) (gap:2*δ<a*d^(2*N))
    (p:ℝ) (pid:(ν.prod ν).real (markedPairs a)=p) (hp:0<p) (frac:2*(m:ℝ)≤(N:ℝ)*p/2):
    (Measure.pi (fun _:Fin N=>ν)).real (nearCoefficients N B I δ) ≤ 1/√((m:ℝ)+1)+4/((N:ℝ)*p):=by
  classical
  let η:=ν.prod ν
  let M:=Measure.pi (fun _:Fin N=>η)
  let W:=uniformOn (Set.univ:Set (Finset (Fin N)))
  let S:=nearCoefficients N B I δ
  let bad:Set (Fin N→ℝ×ℝ):={v|((goodSites N (markedPairs a) v).card:ℝ)<(N:ℝ)*p/2}
  let q:ℝ:=1/√((m:ℝ)+1)
  have cq:0≤q:=by dsimp only [q];positivity
  have mc:MeasurableSet S:=(near_coefficients_closed N B hB I hI δ).measurableSet
  let H:Set (Finset (Fin N)×(Fin N→ℝ×ℝ)):=(fun z=>chooseCopy z.1 z.2) ⁻¹' S
  have hm:MeasurableSet H:=chooseCopy_meas mc
  have rep:(W.prod M) H=(Measure.pi (fun _:Fin N=>ν)) S:=(arbitrary_iid_switch_representation ν W).measure_preimage mc.nullMeasurableSet
  have point(v:Fin N→ℝ×ℝ): W ((fun x=>(x,v)) ⁻¹' H) ≤ ENNReal.ofReal q+bad.indicator (fun _=>1) v:=by
    by_cases h:v∈bad
    · rw [Set.indicator_of_mem h];exact prob_le_one.trans (le_add_of_nonneg_left (show 0≤ ENNReal.ofReal q from bot_le))
    · rw [Set.indicator_of_notMem h,add_zero]
      have hgood:2*m≤(goodSites N (markedPairs a) v).card:=by
        have vv:(N:ℝ)*p/2≤((goodSites N (markedPairs a) v).card:ℝ):=le_of_not_gt h
        exact_mod_cast frac.trans vv
      apply (ENNReal.toReal_le_toReal (measure_ne_top W _) ENNReal.ofReal_ne_top).mp
      rw [ENNReal.toReal_ofReal cq]
      exact adaptive_mask_small_end N m B I v ha hd d1 sep ep gap hgood
  have tot:(W.prod M) H≤ENNReal.ofReal q+M bad:=by
    rw [Measure.prod_apply_symm hm]
    apply (lintegral_mono point).trans
    rw [lintegral_add_left measurable_const]
    simpa only [lintegral_const,measure_univ,mul_one,one_mul] using
      add_le_add_right (lintegral_indicator_const_le (μ:=M) bad 1) (ENNReal.ofReal q)
  have realbd:=ENNReal.toReal_mono (by finiteness : ENNReal.ofReal q+M bad≠⊤) tot
  rw [rep,ENNReal.toReal_add ENNReal.ofReal_ne_top (measure_ne_top M _),ENNReal.toReal_ofReal cq] at realbd
  apply realbd.trans (add_le_add_right ?_ q)
  have e:η.real (markedPairs a)=p:=pid
  have C:=good_sites_chebyshev η (markedPairs a) (markedPairs_meas a) (e.symm ▸ hp) N hN
  rw [e] at C
  change M.real bad≤4/((N:ℝ)*p)
  exact C
#print axioms iid_small_end_bound
end KiwiLean.R033
