import KiwiLean.P5d.GapCertificate

/-! Upper semicontinuity comes from closed cell-hit events and the
infimum formula. For the other direction, the strict finite-mesh
certificate persists under weak limits at fixed trace. No uniformity
of Gaussian density or high-probability constants is assumed. -/
namespace KiwiLean.P5d
open MeasureTheory Filter Real
open scoped Topology
noncomputable section

variable {d : ℕ} {B : ProbabilityMeasure (WalkPath d)}
    {C : ℕ → ProbabilityMeasure (WalkPath d)} {c V : ℝ}

theorem gamma_eventual_upper (h : Tendsto C atTop (𝓝 B)) (hc : gamma B < c) :
    ∀ᶠ n in atTop, gamma (C n) < c := by
  obtain ⟨_,⟨j,rfl⟩,hj⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _)
    (show rateInf (a B) < c from hc)
  let k := j+1
  have hp := zero_lt_one.trans_le (a_ge_one B k)
  have he : Tendsto (fun n : ℕ ↦ a B k + 1/((n:ℝ)+1)) atTop (𝓝 (a B k)) := by
    simpa only [add_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (a B k)
  have ht : Tendsto (fun n : ℕ ↦ logb 2 (55*(a B k + 1/((n:ℝ)+1))*((k:ℝ)+1)) / k)
      atTop (𝓝 (rate (inflated (a B)) k)) :=
    (((he.const_mul 55).mul_const ((k:ℝ)+1)).logb (by positivity)).div_const k
  obtain ⟨n,hn⟩ := (ht.eventually_lt_const hj).exists
  have hu : ∀ᶠ i in atTop, a (C i) k ≤ a B k + 1/((n:ℝ)+1) :=
    eventual_layers_upper (φ := fun l ↦ (l:ℝ)) h (count_le (2^k)) (count_closed (2^k))
      (by simp) (fun _ _ h' ↦ Nat.cast_le.mpr h') _ (by positivity)
  filter_upwards [hu] with i hi
  refine (rateInf_le (a_ge_one (C i)) (Nat.succ_pos j)).trans_lt (lt_of_le_of_lt ?_ hn)
  have hx := zero_lt_one.trans_le (a_ge_one (C i) k)
  exact div_le_div_of_nonneg_right (logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (by unfold inflated; positivity)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi (by norm_num))
      (by positivity))) (Nat.cast_nonneg _)

theorem Certified.eventual (hcert : Certified B V c) (h : Tendsto C atTop (𝓝 B)) :
    ∀ᶠ n in atTop, Certified (C n) V c := by
  obtain ⟨m,K,J,w,u,p,hK,hJ,hw,hu,hp,hsize,hv,hg,hr⟩ := hcert
  let G := meshGap (d := d) m K (14*u)
  let A := endpointLarge (d := d) m u
  let ε := (gapSurplus B m K u - (p + ((m:ℝ)+1)*(3/4:ℝ)^J))/4
  have he : 0 < ε := by unfold ε; linarith only [hg]
  have hm : IsOpen G := meshGap_open _ _ _
  have ha : IsClosed A := endpointLarge_closed _ _
  have ht : Tendsto (fun n ↦ meshLaw m (C n)) atTop (𝓝 (meshLaw m B)) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h (meshSample_continuous m)
  filter_upwards [eventual_closed_bound ht hm.isClosed_compl he,eventual_closed_bound ht ha he]
    with n hn hn'
  refine ⟨m,K,J,w,u,p,hK,hJ,hw,hu,hp,hsize,hv,?_,hr⟩
  rw [probReal_compl_eq_one_sub hm.measurableSet,
    probReal_compl_eq_one_sub hm.measurableSet] at hn
  change p + ((m:ℝ)+1)*(3/4:ℝ)^J <
    (meshLaw m (C n) : Measure (Fin (m+2) → VectorD d)).real G -
      2 * (meshLaw m (C n) : Measure (Fin (m+2) → VectorD d)).real A
  have hε : p + ((m:ℝ)+1)*(3/4:ℝ)^J + 4*ε =
      (meshLaw m B : Measure (Fin (m+2) → VectorD d)).real G -
        2 * (meshLaw m B : Measure (Fin (m+2) → VectorD d)).real A := by
    change p + ((m:ℝ)+1)*(3/4:ℝ)^J + 4*ε = gapSurplus B m K u
    unfold ε
    ring
  linarith only [hn,hn',he,hε]

theorem Certified.le_gamma {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {X : Ω → ℕ → VectorD d}
    (hc : Certified B (traceVariance X (P : Measure Ω)) c)
    (h : WalkIID X (P : Measure Ω)) (hB : BrownianMesh X (P : Measure Ω) B) :
    c ≤ gamma B := by
  by_contra! hlt
  have hle (n : ℕ) : expectedStrict P X (2^n) ≤ b P X n :=
    integral_mono (h.strict_integrable _) (h.weak_integrable _)
      (fun ω ↦ Nat.cast_le.mpr (strict_le_weak _ _))
  have hu := (h.weak_rate hB).mono (t := fun n ↦ expectedStrict P X (2^n))
    (fun _ ↦ h.strict_mean_pos _ (by positivity)) hle
  obtain ⟨n,hl,hr⟩ := ((h.certified_rate hB hc).and (hu _ hlt)).exists
  exact hl.not_ge hr.le

theorem gamma_tendsto_of_fixed_trace (h : Tendsto C atTop (𝓝 B)) (hg : GapComplete B V)
    (hh : ∀ n c, Certified (C n) V c → c ≤ gamma (C n)) :
    Tendsto (fun n ↦ gamma (C n)) atTop (𝓝 (gamma B)) := by
  apply tendsto_order.mpr
  refine ⟨?_,fun _ hc ↦ gamma_eventual_upper h hc⟩
  intro c hc
  by_cases hn : c < 0
  · exact Eventually.of_forall fun n ↦ hn.trans_le (gamma_nonneg (C n))
  obtain ⟨r,hr,hr'⟩ := exists_between hc
  filter_upwards [(hg r ((le_of_not_gt hn).trans hr.le) hr').eventual h] with n hn'
  exact hr.trans_le (hh n r hn')

#print axioms gamma_eventual_upper
#print axioms Certified.eventual
#print axioms gamma_tendsto_of_fixed_trace
end
end KiwiLean.P5d
