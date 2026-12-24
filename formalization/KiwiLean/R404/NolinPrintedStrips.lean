import KiwiLean.R404.NolinLengthFromArms
import KiwiLean.R404.Dec24GPSOnePhysicalCircle

/-! Derive the whole strip family from the fixed-word comparison and
critical disk estimates. The comparison only applies up to the first
failure. At an attempted first failure the previous square tests hold
by definition, so Russo's formula may use the comparison without a
prior estimate on the characteristic length. -/

noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms.RectangleBlock
open Set MeasureTheory Filter Clock KiwiLean.R398.Arm
open scoped Classical Topology

/-- Beyond a fixed scale, an unpadded first-failure guard implies the
length condition on the padded board, uniformly over all biases. -/
theorem first_square_in_padded_window {ε : ℝ} (ep : 0 < ε) (eh : ε < 1/2) :
    ∀ᶠ k : ℕ in atTop, ∀ p : Bias, Nolin.NoEarlier ε p k →
      embeddedWindow p (nolinLength ε) k := by
  let a : Bias := ⟨ε,ep.le,by linarith⟩
  have ac : a < critical := eh
  obtain ⟨n,sm,np⟩ := ((subcritical_square_small ac ep).and (eventually_gt_atTop 0)).exists
  filter_upwards [eventually_gt_atTop n] with k kn p good
  by_cases pc : (p:ℝ) = 1/2
  · exact Or.inl pc
  right
  have near : |(p:ℝ)-1/2| < 1/2-ε := by
    by_contra! h
    have low : Nolin.minority p ≤ a := by
      change (Nolin.minority p:ℝ) ≤ ε
      rw [Nolin.minority_formula]
      linarith
    exact good n kn ⟨np,(siteLaw_real_mono_of_increasing low
      ((local_horizontalRect _ _ _ _).measurableSet (axisRectangle_finite _ _ _ _))
      (RectPivotal.upper_increasing (upper_horizontalRect 0 0 n n))).trans sm.le⟩
  have found := first_square_exists ep p (fun h => pc (congrArg Subtype.val h))
  have before : k ≤ Nolin.crossingLength ε p := by
    by_contra! h
    apply good _ h
    rw [Nolin.crossingLength,dite_eq_left found]
    exact Nat.find_spec found
  rw [nolinLength_eq_add_two eh near found]
  exact_mod_cast (show k ≤ Nolin.crossingLength ε p + 2 by omega)

/-- Price the four-arm event at every still-eligible bias directly from
the per-word comparison. The critical four-arm bound concerns a single
fixed inner circle. -/
theorem guarded_four_from_printed {ε C : ℝ} {D : ℝ → Set Site}
    (ep : 0 < ε) (eh : ε < 1/2)
    (circles : ∀ᶠ R in atTop, BoundaryCircle (D R) R C)
    (mixed : FixedCircleFourUpper D C) (src : PrintedNolinFour ε) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ k : ℕ, 1 ≤ k → ∀ p : Bias, Nolin.NoEarlier ε p k → ∀ x : Site,
      (siteLaw p).real {ω | Pivotal.FourBox ω x k} ≤ K * (k:ℝ)^(-(5/4:ℝ)) := by
  let : Fintype FourWords := Fintype.ofFinite _
  obtain ⟨B,bn,free,comp⟩ := printed_four_uniform src
  obtain ⟨A,_,crit⟩ := four_word_power_one_inner circles mixed
  obtain ⟨N,tail⟩ := eventually_atTop.mp
    ((crit.and (first_square_in_padded_window ep eh)).and (eventually_gt_atTop 2))
  let V := (Fintype.card FourWords:ℝ) * (B*A)
  let K := max 1 (max V ((N:ℝ)^(5/4:ℝ)))
  refine ⟨K,le_max_left _ _,?_⟩
  intro k k1 p guard x
  have kp : 0 < (k:ℝ) := by exact_mod_cast k1
  apply (Clock.four_prob_le_origin p x k).trans
  by_cases nk : N ≤ k
  · obtain ⟨⟨power,valid⟩,kk⟩ := tail k nk
    have each (s : FourWords) : (siteLaw p).real (fourCyclic free k s.val) ≤
        B * (A * (k:ℝ)^(-(5/4:ℝ))) :=
      (comp p k kk (valid p guard) s).trans (mul_le_mul_of_nonneg_left (power free s) bn)
    calc
      _ ≤ _ := measureReal_mono (four_box_covered free kk)
      _ ≤ _ := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _s : FourWords, B * (A * (k:ℝ)^(-(5/4:ℝ))) :=
        Finset.sum_le_sum (fun s _ => each s)
      _ = V * (k:ℝ)^(-(5/4:ℝ)) := by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        unfold V
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)
  · rw [Real.rpow_neg kp.le,← div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos kp _)]
    refine (mul_le_of_le_one_left (by positivity) (show boxMass p k ≤ 1 from measureReal_le_one)).trans ?_
    have kn : (k:ℝ) ≤ N := by exact_mod_cast (le_of_not_ge nk)
    exact (Real.rpow_le_rpow kp.le kn (by norm_num)).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- The profile theorem's fixed-word and disk inputs suffice for every
relaxed crossing threshold, including those different from ε. -/
theorem published_strips_from_printed_four {ε C c d : ℝ} {D : ℝ → Set Site}
    (ep : 0 < ε) (eh : ε < 1/2) (hc : 0 < c) (hd : 0 < d)
    (circles : ∀ᶠ R in atTop, BoundaryCircle (D R) R C)
    (sharp4 : Sharp (fun R => annularWeight (D R)) c)
    (disk : Tendsto (fun r : ℝ => r^armExponent * diskProb r) atTop (𝓝 d))
    (mixed : FixedCircleFourUpper D C) (src : PrintedNolinFour ε) :
    ∀ e : ℝ, 0 < e → e < 1/2 → ∃ q g η : ℝ, PublishedStrips e q g η := by
  obtain ⟨K,K1,four⟩ := guarded_four_from_printed ep eh circles mixed src
  have one : ∀ᶠ u : ℝ in atTop, d/2 ≤ u^armExponent * diskProb u ∧ u^armExponent * diskProb u ≤ d+1 :=
    ((disk.eventually_const_lt (half_lt_self hd)).and (disk.eventually_lt_const
      (lt_add_one d))).mono fun _ h => ⟨h.1.le,h.2.le⟩
  obtain ⟨B,H,B0,Hp,delta⟩ := Nolin.square_russo_of_onearm_order (half_pos hd) one K K1
  have sharp := center_from_physical_annuli (disk_domains_of_boundary_circles circles) hc sharp4
  suffices prod : ∀ e : ℝ, 0 < e → e < 1/2 → ∃ g η : ℝ, 0 < g ∧ 0 < η ∧ LowerLengthProduct e g η from
    (finite_rsw_supplies_both finite_bernoulli_rsw prod).1
  intro e pe he
  have sub {p : Bias} {k : ℕ} {u : ℝ} (le : u ≤ max ε e)
      (g : Nolin.NoEarlier (max ε e) p k) : Nolin.NoEarlier u p k :=
    fun m hm bad => g m hm ⟨bad.1,bad.2.trans le⟩
  obtain ⟨b,bp,good⟩ := Nolin.no_early_square_of_guarded_four (max_lt eh he) B0 Hp delta
    (fun k k1 p g => four k k1 p (sub (le_max_left _ _) g))
  exact lower_length_product_of_guard he bp
    (fun p t small => sub (le_max_right _ _) (good p t small)) (first_square_exists pe) hc sharp.powerOrder

#print axioms first_square_in_padded_window
#print axioms guarded_four_from_printed
#print axioms published_strips_from_printed_four
end KiwiLean.R404.Triangular.OrdinaryArms.RectangleBlock
