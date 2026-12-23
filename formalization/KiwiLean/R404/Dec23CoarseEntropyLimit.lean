import KiwiLean.R404.Dec23SealedEntranceMass
import KiwiLean.R404.Dec23QuadraticBandFloor
import KiwiLean.R404.Dec23EntropySizeRatio
import KiwiLean.R404.Dec23TrueCentralRatio
/-! An all-size lower and a genuinely unregularized central cluster
law from just coarse Bernoulli rectangles and seals. There is no
one-arm exponent, sharp cluster tail, or Fourier estimate here. -/
noncomputable section
open Real Set Function Relation MeasureTheory Filter
open scoped ENNReal Classical Topology
namespace KiwiLean.R404.Triangular.CoarseEntropy
open KiwiLean.R398.Arm

theorem floor_from_coarse_rectangles {p:Icc (0:ℝ) 1} (p0:0<(p:ℝ)) (p1:(p:ℝ)<1)
    {s q:ℝ} (sp:0<s) (qp:0<q)
    (strip:∀L:ℕ,20 ≤ L → ∃W:ℕ,L ≤ W ∧ s ≤ (siteLaw p).real (horizontalRect 0 0 W L))
    (ring:∀L:ℕ,20 ≤ L → q ≤ (siteLaw p).real (closedSeal (4*L))) :
    ∃K:ℝ,0<K ∧ ∀ᶠ n:ℕ in atTop,exp (-K*sqrt (n:ℝ)*log (n:ℝ)) ≤ fullVolumeMass p n := by
  let δ:ℝ:=s*q/164
  have dp:0<δ:=by dsimp only [δ];positivity
  have block:∀ᶠ L:ℕ in atTop,∃a:ℕ,L ≤ a ∧ a ≤ 81*L^2 ∧ δ*(a:ℝ)^(-(3:ℝ)) ≤ fullVolumeMass p a := by
    filter_upwards [eventually_ge_atTop (20:ℕ)] with L lp
    obtain ⟨W,lw,f⟩:=strip L lp
    obtain ⟨a,la,ab,hit⟩:=finite_quadratic_atom p (by omega : 0<L) lw sp.le qp.le f (ring L lp)
    have a0:0<(a:ℝ):=by exact_mod_cast (show 0<a by omega)
    have lc:(L:ℝ) ≤ a:=by exact_mod_cast la
    refine ⟨a,la,ab,?_⟩
    rw [Real.rpow_neg a0.le,Real.rpow_ofNat,←div_eq_mul_inv,div_le_iff₀ (pow_pos a0 _)]
    have le: (L:ℝ)^3  ≤  (a:ℝ)^3 := pow_le_pow_left₀ (Nat.cast_nonneg _) lc _
    have cap:=mul_le_mul_of_nonneg_right le (show 0 ≤ fullVolumeMass p a from measureReal_nonneg)
    dsimp only [δ]
    nlinarith only [cap,hit]
  exact IntervalSmoothing.root_log_floor (fun _=>measureReal_nonneg)
    (positive_exact_mass p p0 p1 (by decide : 0<1))
    (fun _ _ ha hb=>AnimalJoin.cluster_supermultiplicative p ha hb) (by norm_num : (0:ℝ) ≤ 3) dp (by decide : 0<81) block

theorem true_central_of_coarse_rectangles {s q:ℝ} (sp:0<s) (qp:0<q)
    (strip:∀L:ℕ,20 ≤ L → ∃W:ℕ,L ≤ W ∧ s ≤ (siteLaw critical).real (horizontalRect 0 0 W L))
    (ring:∀L:ℕ,20 ≤ L → q ≤ (siteLaw critical).real (closedSeal (4*L)))
    {p:ℕ→Icc (0:ℝ) 1}
    (scale:Tendsto (fun n:ℕ=>(n:ℝ)^(3/4:ℝ)*sqrt (log (n:ℝ))*|2*(p n:ℝ)-1|) atTop (𝓝 0)) :
    Tendsto (fun n:ℕ=>fullVolumeMass (p n) n / fullVolumeMass critical n) atTop (𝓝 1) := by
  obtain ⟨K,Kp,floor⟩:=floor_from_coarse_rectangles (by norm_num [critical]) (by norm_num [critical]) sp qp strip ring
  let h (n:ℕ):=K*sqrt (n:ℝ)*log (n:ℝ)
  have ltop:Tendsto (fun n:ℕ=>log (n:ℝ)) atTop atTop:=Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have stop:Tendsto (fun n:ℕ=>sqrt (n:ℝ)) atTop atTop:=Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have ht:Tendsto h atTop atTop := by simpa only [h,mul_assoc] using (stop.atTop_mul_atTop₀ ltop).const_mul_atTop Kp
  have little:Tendsto (fun n:ℕ=>h n/(n:ℝ)) atTop (𝓝 0) := by
    have g: Tendsto (fun x:ℝ=>log x/sqrt x) atTop (𝓝 0) := by
      simpa only [Real.sqrt_eq_rpow] using (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).tendsto_div_nhds_zero
    have g' := (g.comp tendsto_natCast_atTop_atTop).const_mul K
    rw [mul_zero] at g'
    refine g'.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n np
    have xp:0<(n:ℝ):=by exact_mod_cast np
    change K*(log (n:ℝ)/sqrt (n:ℝ)) = K*sqrt (n:ℝ)*log (n:ℝ)/(n:ℝ)
    have st:0<sqrt (n:ℝ):=Real.sqrt_pos.mpr xp
    field_simp [xp.ne',st.ne']
    ring_nf
    simp only [Real.sq_sqrt xp.le]
  have cap:∀ᶠ n:ℕ in atTop,h n ≤ (n:ℝ)/4 := by
    filter_upwards [little.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1/4)),eventually_gt_atTop (0:ℕ)] with n hr hn
    have nn:0<(n:ℝ):=by exact_mod_cast hn
    have L:h n ≤ (1/4)*(n:ℝ):=(div_le_iff₀ nn).mp hr.le
    linarith only [L]
  apply entropy_ratio_limit ht cap (by simpa only [h,neg_mul] using floor)
  have scaled := scale.const_mul (sqrt K)
  rw [mul_zero] at scaled
  refine scaled.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have xp:0<(n:ℝ):=by exact_mod_cast hn
  have lp:=Real.log_natCast_nonneg n
  have poweq:((n:ℝ)^(3/4:ℝ))^2 = (n:ℝ)*sqrt (n:ℝ) := by
    calc _ = (n:ℝ)^(1+(1/2:ℝ)) := by rw [←Real.rpow_mul_natCast xp.le];norm_num
         _ = _ := by rw [Real.rpow_add xp,Real.rpow_one,Real.sqrt_eq_rpow]
  have sq:(sqrt K*(n:ℝ)^(3/4:ℝ)*sqrt (log (n:ℝ)))^2=(n:ℝ)*h n := by
    dsimp only [h];rw [mul_pow,mul_pow,Real.sq_sqrt Kp.le,poweq,Real.sq_sqrt lp];ring
  have eq:sqrt ((n:ℝ)*h n)=sqrt K*(n:ℝ)^(3/4:ℝ)*sqrt (log (n:ℝ)) := by
    rw [←sq,Real.sqrt_sq (by positivity)]
  rw [eq];ring

#print axioms floor_from_coarse_rectangles
#print axioms true_central_of_coarse_rectangles
end KiwiLean.R404.Triangular.CoarseEntropy
