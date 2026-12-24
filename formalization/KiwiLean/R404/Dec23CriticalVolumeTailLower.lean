import KiwiLean.R404.Dec23OneReservoirTail
import KiwiLean.R404.Dec23CriticalGridTail
import KiwiLean.R404.Dec23GoodRecordsFromDisk
import KiwiLean.R404.TriangularRecenteredReservoirMass
import KiwiLean.R404.Dec23FinitePhysicalTail

/-! A one-box positive exterior record and one genuinely large interior mark
already give the sharp cumulative lower power. Thus no local inversion, no
atom estimate and no continuum law is needed to price a finite large cluster. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real MeasureTheory ProbabilityTheory Finset RectPivotal KiwiLean.R398.Arm
open scoped ENNReal Topology Classical BigOperators ProbabilityTheory

theorem critical_finite_tail_lower_from_disk {c:ℝ} (hc:0<c)
    (lim:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c)):
    ∃ b:ℝ,0<b ∧ ∀ᶠ n:ℕ in atTop,b*(n:ℝ)^(-(5/91:ℝ))≤finiteClusterVolumeTail critical n:=by
  obtain ⟨K,b,Kp,bp,arms⟩:=critical_box_arms_from_disk_limit hc lim
  obtain ⟨L,δ,δ0,mark⟩:=critical_canonical_marginal_tail Kp.le bp 1 arms
  obtain ⟨a,t,_B,ap,tp,_t1,_Bp,good⟩:=critical_good_records_from_disk hc lim
  let d:=min δ 1
  have d0:d≠0:=(lt_min (pos_iff_ne_zero.mpr δ0) zero_lt_one).ne'
  have df:d≠⊤:=ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have dp:0<d.toReal:=ENNReal.toReal_pos d0 df
  let scale:=fun n:ℕ=>(n:ℝ)^(1/volumeExponent)
  have grow:Tendsto scale atTop atTop:=(tendsto_rpow_atTop
    (by norm_num [volumeExponent]:(0:ℝ)<1/volumeExponent)).comp tendsto_natCast_atTop_atTop
  refine ⟨d.toReal*(a*t)*(2:ℝ)^(-armExponent),mul_pos (mul_pos dp (mul_pos ap tp)) (Real.rpow_pos_of_pos (by norm_num) _),?_⟩
  filter_upwards [grow.eventually_ge_atTop ((max 2000 L:ℕ):ℝ),eventually_gt_atTop (0:ℕ)] with n rlow np
  let R:=scale n
  let l:=⌈R⌉₊
  have rp:0<R:=Real.rpow_pos_of_pos (Nat.cast_pos.mpr np) _
  have rl:R≤(l:ℝ):=Nat.le_ceil _
  have hlN:max 2000 L≤l:=by exact_mod_cast rlow.trans rl
  have hl:2000≤l:=(le_max_left _ _).trans hlN
  have hL:L≤l:=(le_max_right _ _).trans hlN
  have lp:0<l:=by omega
  have r1:1≤R:=by
    have one:(1:ℝ)≤((max 2000 L:ℕ):ℝ):=by exact_mod_cast (show 1≤max 2000 L by omega)
    exact one.trans rlow
  have lupper:(l:ℝ)≤2*R:=by linarith only [Nat.ceil_lt_add_one rp.le,r1]
  have card:R^volumeExponent=(n:ℝ):=by
    change ((n:ℝ)^(1/volumeExponent))^volumeExponent=_
    rw [←Real.rpow_mul (Nat.cast_nonneg _),div_mul_cancel₀ _ (by norm_num [volumeExponent]),Real.rpow_one]
  have large:(n:ℝ)≤4*(1:ℝ)*(l:ℝ)^volumeExponent:=by
    rw [←card]
    have h:=Real.rpow_le_rpow rp.le rl (by norm_num [volumeExponent]:0≤volumeExponent)
    have non:=Real.rpow_nonneg (Nat.cast_nonneg l) volumeExponent
    linarith
  let conf:=shieldConfinement_of_rectangle_intersection (k:=1) recordRectangleCrossingsIntersect lp
  let Q:=canonicalShieldPartition critical (by decide:0<1) lp conf
  obtain ⟨I,mass,each⟩:=good 1 l (by decide) hl
  let J (i:CanonicalShieldCode (by decide:0<1) lp conf):Fin (Q.count i):=canonicalShieldIndex critical i 0
  have one (i) (hi:i∈I):d.toReal≤(Q.marginal i (J i)).real {v:ℕ|n≤v}:=by
    let C:=i.val.1 (0:Fin 1)
    let seed:=C.recenter.val.vertex 0
    have hs:seed∈C.recenter.boundary:=⟨0,rfl⟩
    have law:Q.marginal i (J i)=Measure.map (C.recenter.fixedInteriorCount seed) (siteLaw critical):=
      (canonicalShieldPartition_conditional_wiredMassLaw critical i (each i hi).1 0).trans
        (C.recentered_wiredMassLaw_eq_fixedInterior (i.val.1.layout lp) (0:Fin 1) rfl rfl hs critical)
    rw [law,map_measureReal_apply (C.recenter.measurable_fixedInteriorCount seed) (Set.to_countable _).measurableSet]
    have sub:{ω|4*(1:ℝ)*(l:ℝ)^volumeExponent≤(C.recenter.fixedInteriorCount seed ω:ℝ)}
        ⊆ (C.recenter.fixedInteriorCount seed) ⁻¹' {v:ℕ|n≤v}:=by
      intro ω hw
      exact_mod_cast large.trans hw
    exact ENNReal.toReal_mono (measure_ne_top _ _) ((min_le_left δ 1).trans ((mark hL C.recenter hs).trans (measure_mono sub)))
  have price:=Q.finite_tail_lower_one_mark I n J one
  have Rp:R^(-armExponent)=(n:ℝ)^(-(5/91:ℝ)):=by
    change ((n:ℝ)^(1/volumeExponent))^(-armExponent)=_
    rw [←Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num [armExponent,volumeExponent]
  have rpow:(2*R)^(-armExponent)≤(l:ℝ)^(-armExponent):=
    Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr lp) lupper (by norm_num [armExponent])
  calc d.toReal*(a*t)*(2:ℝ)^(-armExponent)*(n:ℝ)^(-(5/91:ℝ))=d.toReal*((a*t)*((2*R)^(-armExponent))):=by
          rw [Real.mul_rpow (by norm_num:(0:ℝ)≤2) rp.le,Rp];ring
       _ ≤ d.toReal*((a*t)*(l:ℝ)^(-armExponent)):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left rpow (mul_pos ap tp).le) dp.le
       _ ≤ d.toReal*(∑i∈I,(siteLaw critical).real (Q.record i)):=mul_le_mul_of_nonneg_left (by simpa only [pow_one] using mass) dp.le
       _ ≤ _:=price

#print axioms critical_finite_tail_lower_from_disk
end KiwiLean.R404.Triangular.RecordCross
end
