import KiwiLean.R404.GateAreaExtension

/-! A bound on the bias before square failure upgrades a local lower
estimate to the full gate comparison. Each step enlarges the physical
window by a factor of two, paying only a fixed price from RSW. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin.Gates
open Set MeasureTheory Filter KiwiLean.R398.Arm RectPivotal
open scoped Classical

private theorem widen {r s : ℕ} (rp : 0 < r) (rs : r ≤ s) (le : 4*s ≤ 34*r) :
    cross r (34*r) (34*r) ⊆ cross s (4*s) (4*s) := by
  have move : spoke r (34*r) ⊆ spoke s (4*s) := by
    intro ω h
    obtain ⟨u,v,adj,endpt,w⟩ := clip_spoke (h:=((4*s:ℕ):ℤ)) (by omega) (by omega) h
    refine ⟨u,v,adj,endpt,w.mono ?_⟩
    rintro z ⟨⟨a,b,c,d,e⟩,ne⟩
    exact ⟨⟨a,by omega,c,by omega,by omega⟩,ne⟩
  exact fun _ h => ⟨⟨move h.1.1,move h.1.2⟩,move h.2.1,move h.2.2⟩

theorem gate_step {ε : ℝ} (ep : 0 < ε) (eh : ε < 1/2) :
    ∃ c : ℝ, 0 < c ∧ ∀ (r s : ℕ), 0 < r → r ≤ s → 4*s ≤ 34*r →
    ∀ p : Icc (0:ℝ) 1, (p:ℝ) < 1/2 → NoEarlier ε p (4*s+1) →
    mass p r * c ≤ mass p s := by
  obtain ⟨q,qp,rail_est⟩ := rail_lower ep eh
  refine ⟨q^2*q^2,by positivity,?_⟩
  intro r s rp rs reach p pc guard
  have refl : p ≤ unitInterval.symm p := by
    change (p:ℝ) ≤ 1 - (p:ℝ)
    linarith
  have square : ε ≤ (siteLaw p).real (horizontalRect 0 0 (2*r) (2*r)) := by
    by_contra! h
    exact guard (2*r) (by omega) ⟨by omega,by rw [show minority p = p from min_eq_left refl]; exact h.le⟩
  have other := square.trans (siteLaw_real_mono_of_increasing refl
    ((local_horizontalRect _ _ _ _).measurableSet (axisRectangle_finite _ _ _ _))
    (upper_increasing (upper_horizontalRect 0 0 (2*r) (2*r))))
  have lower := mul_le_mul (pow_le_pow_left₀ qp.le (rail_est p r rp square) 2)
    (pow_le_pow_left₀ qp.le (rail_est _ r rp other) 2) (sq_nonneg _) (sq_nonneg _)
  apply (mul_le_mul_of_nonneg_left lower measureReal_nonneg).trans
  rw [← mul_assoc]
  exact (grow_cross p rp).trans (measureReal_mono (widen rp rs reach))

theorem gate_of_square {ε : ℝ} (ep : 0 < ε) (eh : ε < 1/2) (core : LocalLower)
    (cost : ReciprocalSquare ε) : GateLower ε := by
  obtain ⟨C,Cp,cap⟩ := guard_of_square cost
  obtain ⟨a,b,ap,bp,law⟩ := core
  obtain ⟨c,cp,step⟩ := gate_step ep eh
  have price (j : ℕ) : ∀ᶠ s : ℕ in atTop, ∀ p : Icc (0:ℝ) 1, (p:ℝ) < 1/2 →
      NoEarlier ε p (4*s+1) → (1/2-(p:ℝ)) * (s:ℝ)^(3/4:ℝ) ≤ 2^j*b →
      a*c^j ≤ mass p s * (s:ℝ)^(5/4:ℝ) := by
    induction j with
    | zero =>
      simp only [pow_zero,mul_one,one_mul]
      exact law.mono fun _ h p pc _ => h p pc
    | succ j ih =>
      obtain ⟨T,fromT⟩ := eventually_atTop.mp ih
      filter_upwards [eventually_ge_atTop (4*T+8)] with s big p pc good dose
      let r := s/4
      have rp : 0 < r := by unfold r; omega
      have rs : r ≤ s := Nat.div_le_self _ _
      have gain : 2*(r:ℝ)^(3/4:ℝ) ≤ (s:ℝ)^(3/4:ℝ) := by
        have two : (2:ℝ) ≤ (4:ℝ)^(3/4:ℝ) := by
          calc
            _ = (4:ℝ)^(1/2:ℝ) := by rw [← Real.sqrt_eq_rpow]; norm_num
            _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        apply (mul_le_mul_of_nonneg_right two (by positivity : 0 ≤ (r:ℝ)^(3/4:ℝ))).trans
        rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) (Nat.cast_nonneg _)]
        exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast (show 4*r ≤ s by unfold r; omega))
          (by norm_num)
      have half : (1/2-(p:ℝ))*(r:ℝ)^(3/4:ℝ) ≤ 2^j*b := by
        rw [pow_succ] at dose
        linarith only [(mul_le_mul_of_nonneg_left gain (sub_nonneg.mpr pc.le)).trans dose]
      have base := fromT r (by unfold r; omega) p pc (good.shrink le_rfl (by omega)) half
      have paid := step r s rp rs (by unfold r; omega) p pc good
      rw [pow_succ,← mul_assoc]
      apply (mul_le_mul_of_nonneg_right base cp.le).trans
      rw [mul_right_comm]
      exact mul_le_mul paid (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr rs) (by norm_num))
        (by positivity) measureReal_nonneg
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (C/b) (by norm_num : (1:ℝ)<2)
  refine ⟨a*c^j,by positivity,?_⟩
  filter_upwards [cap,price j] with s h g p _ pc good
  exact g p pc good ((h p pc good).trans ((div_lt_iff₀ bp).mp hj).le)

#print axioms gate_of_square
end KiwiLean.R404.Triangular.Nolin.Gates
