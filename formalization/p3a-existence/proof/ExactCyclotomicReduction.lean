import ExactFormalReduction
namespace KiwiLean.P3a
open Polynomial Filter
open scoped BigOperators

/-- Cancel the zero divisor in the analytic product on the whole disk,
including points where the divisor vanishes. -/
theorem reduced_analytic_product {ι : Type*} [Fintype ι] (w : ι → ℕ)
    (hw : ∀ i, 0 < w i) (F H : ℂ → ℂ) (U Q R : ℂ[X])
    (hU0 : U.coeff 0 = 1)
    (hQ : Q = (∏ i, U.comp (X^w i)) * R)
    (hF : ∀ z, ‖z‖<1 → (1-z)*(∏ i,F (z^w i)) = Q.eval z)
    (hH : ∀ z, ‖z‖<1 → AnalyticAt ℂ H z ∧ F z = U.eval z * H z) :
    ∀ z, ‖z‖<1 → (1-z)*(∏ i,H (z^w i)) = R.eval z := by
  let L (z : ℂ) := (1-z)*(∏ i,H (z^w i))
  let D (z : ℂ) := ∏ i,U.eval (z^w i)
  have han : AnalyticOnNhd ℂ L (Metric.ball 0 1) := by
    intro z hz
    have hz' : ‖z‖ < 1 := by simpa only [Metric.mem_ball,dist_zero_right] using hz
    apply (analyticAt_const.sub analyticAt_id).mul
    apply Finset.analyticAt_fun_prod
    intro i _
    have hp : ‖z^w i‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hz' (hw i).ne'
    exact AnalyticAt.comp (hH _ hp).1 (analyticAt_id.pow _)
  have hD0 : D 0 = 1 := by
    change (∏ i, U.eval ((0:ℂ)^w i)) = 1
    have hzero (i : ι) : (0 : ℂ)^w i = 0 := zero_pow (hw i).ne'
    simp [hzero,← coeff_zero_eq_eval_zero,hU0]
  have hDn : ∀ᶠ z in nhds (0:ℂ), D z ≠ 0 := by
    have hh : ContinuousAt D 0 := by
      have HAN : AnalyticAt ℂ D 0 := by
        apply Finset.analyticAt_fun_prod
        intro i _
        exact AnalyticAt.comp ((AnalyticOnNhd.eval_polynomial U) _ (Set.mem_univ _))
          (analyticAt_id.pow _)
      exact HAN.continuousAt
    exact hh.eventually_ne (by rw [hD0]; exact one_ne_zero)
  have hb : ∀ᶠ z in nhds (0:ℂ), ‖z‖ < 1 := by
    have hball : Metric.ball (0:ℂ) 1 ∈ nhds (0:ℂ) :=
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)
    filter_upwards [hball] with x hx
    simpa only [Metric.mem_ball,dist_zero_right] using hx
  have heq : L =ᶠ[nhds 0] (fun z => R.eval z) := by
    filter_upwards [hb,hDn] with x hx hxn
    have ha (i : ι) : F (x^w i) = U.eval (x^w i) * H (x^w i) := by
      apply (hH _ ?_).2
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hx (hw i).ne'
    have hprod := hF x hx
    rw [hQ, eval_mul, eval_prod] at hprod
    simp only [eval_comp, eval_pow, eval_X] at hprod
    have hp := Finset.prod_congr (s₁:=Finset.univ) rfl (fun i _ => ha i)
    rw [hp, Finset.prod_mul_distrib] at hprod
    apply mul_left_cancel₀ hxn
    rw [← hprod]
    dsimp [D,L]
    ring
  have he := han.eqOn_of_preconnected_of_eventuallyEq
    ((AnalyticOnNhd.eval_polynomial R).mono (Set.subset_univ _)) ((convex_ball (0:ℂ) 1).isPreconnected)
    (Metric.mem_ball_self zero_lt_one) heq
  intro z hz
  exact he (by simpa only [Metric.mem_ball,dist_zero_right] using hz)

/-- The original positive-weight ordered counts, on a normalized set, reduce
to the weighted product of one zero-free analytic function and a numerator
whose only roots are roots of unity. -/
theorem normalized_counts_cyclotomic_reduction {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → ℕ) (hw : ∀ i, 0 < w i) (A : Set ℕ) (hA : 0 ∈ A)
    (N C : ℕ) (hc : 0 < C) (hcount : ∀ n ≥ N, repCount w A n = C) :
    ∃ (U R : ℤ[X]) (H : ℂ → ℂ) (B : PowerSeries ℤ),
      U.coeff 0 = 1 ∧ R.coeff 0 = 1 ∧ R.eval 1 ≠ 0 ∧ H 0 = 1 ∧
      PowerSeries.constantCoeff B = 1 ∧ characteristicSeries A = (U : PowerSeries ℤ) * B ∧
      (1-PowerSeries.X)*(∏ i, PowerSeries.expand (w i) (hw i).ne' B) = (R : PowerSeries ℤ) ∧
      (∀ y : ℂ, (R.map (algebraMap ℤ ℂ)).IsRoot y → ∃ n : ℕ, 0 < n ∧ y^n = 1) ∧
      (∀ z, ‖z‖ < 1 → AnalyticAt ℂ H z ∧ H z ≠ 0 ∧
        evalAbsSeries (characteristicSeries A) z = U.eval₂ (algebraMap ℤ ℂ) z * H z ∧
        (1-z)*(∏ i,H (z^w i)) = R.eval₂ (algebraMap ℤ ℂ) z) ∧
      (∀ z, ¬IsNontorsionPoint z → U.eval₂ (algebraMap ℤ ℂ) z ≠ 0) := by
  classical
  let F := evalAbsSeries (characteristicSeries A)
  obtain ⟨Q,hQ1,hQseries⟩ := exact_weighted_product_of_eventual_constancy hw A N C hcount
  have hF := analytic_product_of_given_series hw A hQseries
  have hF0 : F 0 = 1 := characteristic_eval_zero_of_normalized A hA
  have hQ0 : Q.coeff 0 = 1 := by
    have H := hF 0 (by simp)
    have hzero (i : ι) : (0 : ℂ)^w i = 0 := zero_pow (hw i).ne'
    simp only [hzero, ← show F 0 = evalAbsSeries (characteristicSeries A) 0 from rfl,
      hF0, Finset.prod_const_one, sub_zero, mul_one, eval₂_at_zero] at H
    apply (show Function.Injective (Int.castRingHom ℂ) from Int.cast_injective)
    simpa only [map_one] using H.symm
  have hq : Q.map (algebraMap ℤ ℂ) ≠ 0 := by
    intro h
    have H := congrArg (fun P : ℂ[X] => P.eval 1) h
    rw [eval_map,eval₂_at_one, eval_zero,hQ1] at H
    exact hc.ne' (Nat.cast_eq_zero.mp (show (C : ℂ) = 0 by simpa only [map_natCast] using H))
  have han (z : ℂ) (hz : ‖z‖ < 1) : AnalyticAt ℂ F z :=
    characteristic_analytic_on_disk A z (by simpa only [Metric.mem_ball,dist_zero_right] using hz)
  have hfin (z : ℂ) (hz : ‖z‖ < 1) : analyticOrderAt F z ≠ ⊤ := by
    obtain ⟨d,hd,_⟩ := characteristic_locally_has_unique_order A hA z
      (by simpa only [Metric.mem_ball,dist_zero_right] using hz)
    change ∃ g, AnalyticAt ℂ g z ∧ g z ≠ 0 ∧ _ at hd
    exact ((han z hz).analyticOrderAt_eq_natCast.mpr hd).trans_ne (ENat.natCast_ne_top d)
  let S := Finset.univ.image w
  have hS : S.Nonempty := Finset.univ_nonempty.image w
  let k := S.min' hS
  have hk_mem : k ∈ S := Finset.min'_mem _ _
  obtain ⟨i₀,_,hki⟩ := Finset.mem_image.mp hk_mem
  have hk : 0 < k := hki ▸ hw i₀
  let L := {i : ι // w i = k}
  let J := {i : ι // ¬w i = k}
  let m := Fintype.card L
  let l := Fintype.equivFin L
  have hm : 0 < m := Fintype.card_pos_iff.mpr ⟨⟨i₀,hki⟩⟩
  let e : Fin m ⊕ J ≃ ι :=
    (Equiv.sumCongr l.symm (Equiv.refl J)).trans (Equiv.sumCompl (fun i => w i = k))
  let v (i : J) : ℕ := w i
  have hv (i : J) : k < v i := by
    apply lt_of_le_of_ne (Finset.min'_le S (w i) (Finset.mem_image_of_mem w (Finset.mem_univ _)))
    exact Ne.symm i.2
  have hl (i : Fin m) : w (e (Sum.inl i)) = k := (l.symm i).2
  have hg (i : J) : w (e (Sum.inr i)) = v i := rfl
  have hrec (y : ℂ) (hy : ‖y‖ < 1) (hy0 : y ≠ 0) :
      ((Q.map (algebraMap ℤ ℂ)).rootMultiplicity y : ℕ∞) =
        (∑ _ : Fin m, analyticOrderAt F (y^k)) + ∑ i, analyticOrderAt F (y^v i) := by
    have H := weighted_product_orders hw A hF y hy hy0
    rw [← show (fun z : ℂ => (Q.map (algebraMap ℤ ℂ)).eval z) =
       (fun z : ℂ => Q.eval₂ (Int.castRingHom ℂ) z) from funext (fun z => Polynomial.eval_map (algebraMap ℤ ℂ) z)] at H
    rw [analyticOrderAt_eq_rootMultiplicity _ hq, ← e.sum_comp,
      Fintype.sum_sum_type] at H
    simpa only [hl,hg] using H
  obtain ⟨U,hU0,hUdisk,hUsk,hUrec⟩ := exists_Z_disk_divisor hk hm v hv F Q hQ0 hF0 han hfin hrec
  obtain ⟨R,hR0,hQR,hRt⟩ := remove_weighted_nontorsion_divisor hk v hv U Q hU0 hQ0 hUsk hUrec
  let f := algebraMap ℤ ℂ
  have hu : U.map f ≠ 0 := by
    intro h
    have HH := congrArg (fun P : ℂ[X] => P.coeff 0) h
    rw [coeff_map,hU0,map_one,coeff_zero] at HH
    exact one_ne_zero HH
  obtain ⟨H,hH⟩ := exists_zero_free_analytic_quotient F (U.map f) hu han
    (fun z hz => by rw [hUdisk z hz, ENat.natCast_toNat (hfin z hz)])
  have hH0 : H 0 = 1 := by
    have E := (hH 0 (by simp)).2.2
    simpa only [hF0,← coeff_zero_eq_eval_zero,coeff_map,hU0,map_one,one_mul] using E.symm
  have hUprod : (∏ i, U.comp (X^w i)) = (U.comp (X^k))^m * ∏ i, U.comp (X^v i) := by
    rw [← e.prod_comp, Fintype.prod_sum_type]
    simp only [hl,hg,Finset.prod_const, Finset.card_univ,Fintype.card_fin]
  rw [← hUprod] at hQR
  have hRn : R.eval 1 ≠ 0 := by
    intro he
    have H := congrArg (fun V : ℤ[X] => V.eval 1) hQR
    rw [hQ1, eval_mul, he, mul_zero] at H
    exact hc.ne' (by exact_mod_cast H)
  obtain ⟨B,hB0,hUB,hformal⟩ :=
    normalized_integral_formal_quotient w hw A hA U Q R hU0 hQR hQseries
  have hQmap : Q.map f = (∏ i, (U.map f).comp (X^w i)) * R.map f := by
    rw [hQR, Polynomial.map_mul]
    congr 1
    change (mapRingHom f) (∏ i, U.comp (X^w i)) = _
    rw [map_prod]
    simp only [coe_mapRingHom, Polynomial.map_comp, Polynomial.map_pow, map_X]
  have complete := reduced_analytic_product w hw F H (U.map f) (Q.map f) (R.map f)
    (by rw [coeff_map,hU0,map_one]) hQmap
    (fun z hz => by
      rw [eval_map, show f = Int.castRingHom ℂ from Subsingleton.elim _ _]
      exact hF z hz)
    (fun z hz => ⟨(hH z hz).1,(hH z hz).2.2⟩)
  refine ⟨U,R,H,B,hU0,hR0,hRn,hH0,hB0,hUB,hformal,hRt,fun z hz => ⟨(hH z hz).1,(hH z hz).2.1,
    by simpa only [eval_map] using (hH z hz).2.2, by simpa only [eval_map] using complete z hz⟩,?_⟩
  intro z hz hroot
  exact ((Polynomial.rootMultiplicity_pos (p:= U.map f) (x:=z) hu).mpr
    (by simpa only [Polynomial.IsRoot,Polynomial.eval_map] using hroot)).ne' (hUsk z hz)

#print axioms normalized_counts_cyclotomic_reduction
end KiwiLean.P3a
