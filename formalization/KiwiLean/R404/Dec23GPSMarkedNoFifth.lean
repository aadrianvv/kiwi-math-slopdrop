import KiwiLean.R404.Dec23GPSMarkedFifthPrice
import KiwiLean.R404.Dec23GPSFifthScaling

/-! The probability of any *actual fired four-arm site* admitting an extra
annular channel vanishes at fixed outer radius. The mark and configuration
are not treated as conditionally independent after deciding importance:
the three factors come from the punctured innermost and outermost regions
and the separate clock bit. -/
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology Classical
namespace KiwiLean.R404.Triangular.GPSLocal
open GPSMarks GPSScale

def surgeryBad (S:Finset Site) (r t:ℕ) : Set (Config×Config):={b|∃i∈S,
  (shiftConfig i b.1,shiftConfig i b.2)∈{a:Config×Config|a.2 0=true ∧ physicalArms 0 t a.1 ∧ a.1∈fiveZone (r+1) t}}

theorem physical_fifth_price (S:Finset Site) (p q:Bias) {R e c A B D K:ℝ}
    (rp:0<R) (ep:0<e) (cp:0<c) (small:8*e≤c) (mesh:2≤e*R)
    (nn:0≤K) (sites:(S.card:ℝ)≤A*R^2) (marks:q.val*R^(3/4:ℝ)≤B)
    (four:∀h:ℕ,1≤h→(siteLaw p).real {w|physicalArms 0 h w}*(h:ℝ)^(5/4:ℝ)≤D)
    (five:∀s t:ℕ,s+1<t→(siteLaw p).real (fiveZone s t)≤K*((s:ℝ)/(t:ℝ))^2):
    ((siteLaw p).prod (siteLaw q)).real (surgeryBad S ⌊e*R⌋₊ ⌊c*R⌋₊)≤
      (A*B*(D*(2:ℝ)^(5/4:ℝ))*(16*K)/c^2)*e^(3/4:ℝ) :=by
  let r:=⌊e*R⌋₊;let t:=⌊c*R⌋₊
  obtain ⟨r1,sep,inner,ratio⟩:=fifth_floor_geometry ep cp rp small mesh
  have mr:(siteLaw p).real {w|physicalArms 0 r w}*(e*R)^(5/4:ℝ)≤D*(2:ℝ)^(5/4:ℝ):=by
    let W:=(siteLaw p).real {w|physicalArms 0 r w}
    calc W*(e*R)^(5/4:ℝ)≤W*(2*(r:ℝ))^(5/4:ℝ):=mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (mul_nonneg ep.le rp.le) inner (by norm_num)) measureReal_nonneg
         _=W*(r:ℝ)^(5/4:ℝ)*(2:ℝ)^(5/4:ℝ):=by rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (Nat.cast_nonneg _)];ring
         _≤D*(2:ℝ)^(5/4:ℝ):=mul_le_mul_of_nonneg_right (four r r1) (by positivity)
  have f:(siteLaw p).real (fiveZone (r+1) t)≤(16*K)*(e/c)^2:=by
    refine (five (r+1) t sep).trans ?_
    have rat:(((r+1:ℕ):ℝ)/(t:ℝ))^2≤(4*(e/c))^2:=by
      apply pow_le_pow_left₀ (by positivity);push_cast;exact ratio
    calc K*(((r+1:ℕ):ℝ)/(t:ℝ))^2≤K*(4*(e/c))^2:=mul_le_mul_of_nonneg_left rat nn
         _=(16*K)*(e/c)^2:=by ring
  exact (fifth_at_marked_sites S p q (h:=r) (r:=r+1) r1 (by omega) sep).trans
    (marked_fifth_scaling rp ep cp (Nat.cast_nonneg _) q.property.1 measureReal_nonneg measureReal_nonneg
      (by positivity) sites marks mr f)

theorem no_extra_channel_limit (S:ℝ→Finset Site) (p:Bias) (q:ℝ→Bias) {c A B D K:ℝ}
    (cp:0<c) (kn:0≤K) (sites:∀ᶠ R in atTop,((S R).card:ℝ)≤A*R^2)
    (marks:∀ᶠ R in atTop,(q R).val*R^(3/4:ℝ)≤B)
    (four:∀h:ℕ,1≤h→(siteLaw p).real {w|physicalArms 0 h w}*(h:ℝ)^(5/4:ℝ)≤D)
    (five:∀s t:ℕ,s+1<t→(siteLaw p).real (fiveZone s t)≤K*((s:ℝ)/(t:ℝ))^2):
    ∀δ>0,∀ᶠ e in 𝓝[>] (0:ℝ),∀ᶠ R in atTop,
      ((siteLaw p).prod (siteLaw (q R))).real (surgeryBad (S R) ⌊e*R⌋₊ ⌊c*R⌋₊)<δ :=by
  let C:=A*B*(D*(2:ℝ)^(5/4:ℝ))*(16*K)/c^2
  have z:Tendsto (fun e:ℝ=>C*e^(3/4:ℝ)) (𝓝[>] 0) (𝓝 0):=by
    have H:ContinuousAt (fun e:ℝ=>C*e^(3/4:ℝ)) 0:=by fun_prop (disch:=norm_num)
    simpa [Real.zero_rpow (by norm_num : (3/4:ℝ)≠0)] using H.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  intro δ dp
  have near:∀ᶠ e in 𝓝[>] (0:ℝ),e<c/8:=(eventually_lt_nhds (show (0:ℝ)<c/8 by positivity)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,near,z.eventually (eventually_lt_nhds dp)] with e ep small cheap
  change 0<e at ep
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (2/e),sites,marks] with R rp room s m
  have big:2≤e*R:=by simpa only [mul_comm e] using (div_le_iff₀ ep).mp room
  exact (physical_fifth_price (S R) p (q R) rp ep cp (by linarith only [small]) big kn s m four five).trans_lt cheap

#print axioms physical_fifth_price
#print axioms no_extra_channel_limit
end KiwiLean.R404.Triangular.GPSLocal
