import KiwiLean.R007.OrdinaryPhysicalSlope
import KiwiLean.R007.OrdinaryIntegerTube
import KiwiLean.R007.OrdinarySeamScale
import KiwiLean.R007.OrdinarySplitSpaceFloor

/-! A failed middle comparison forces one integer coupling error or
contact with the soft wall in a deep shell. The unit unscaled allowance
covers all thresholds of magnitude at most the physical cut rank. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal KiwiLean.P4a
open KiwiLean.R007.BlockApprox KiwiLean.R007.Switch KiwiLean.R007.BlockFourier.Temperature
open scoped ENNReal Topology MeasureTheory ProbabilityTheory

theorem missed_cut_depth {j K k m : ℕ} (width : exp (j:ℝ) ≤ K) (kp : 0 < k)
    (left : K < k) (right : (k : ℝ) < exp (-(j:ℝ)) * ((m:ℝ)+1)) :
    j ≤ ⌊endDepth (log ((m:ℝ)+1)) (log (k:ℝ))⌋₊ := by
  apply Nat.le_floor
  have pos : 0 < (k:ℝ) := by exact_mod_cast kp
  refine le_min ((le_log_iff_exp_le pos).mpr (width.trans (Nat.cast_le.mpr left.le))) ?_
  have h := log_le_log pos right.le
  rw [log_mul (exp_pos _).ne' (by positivity),log_exp] at h
  linarith only [h]

theorem missed_cut_contact {T D η E x y : ℝ} {k : ℕ} (kp : 0 < k)
    (tk : log (k:ℝ) ∈ Icc 0 T) (dp : 0 ≤ D) (ep : 0 ≤ E) (hn : 0 ≤ η) (hu : η ≤ 1/2)
    (fail : -1 ≤ y)
    (near : |sqrt (k:ℝ) * x - y| ≤ sqrt (k:ℝ) * E * exp (-η * endDepth T (log (k:ℝ)))) :
    softProfile T D η (log (k:ℝ)) - (D+E+1)*(exp (-η))^⌊endDepth T (log (k:ℝ))⌋₊ ≤ x := by
  let d := endDepth T (log (k:ℝ))
  have floor := physical_weight_floor T η k hn hu (by exact_mod_cast kp)
  have lower : -(E+1)*exp (-η*d) ≤ x := by
    apply le_of_mul_le_mul_left _ (sqrt_pos.mpr (by exact_mod_cast kp : 0 < (k:ℝ)))
    dsimp only [d]
    linarith only [floor,fail,(abs_le.mp near).1]
  have upper := decaying_tolerance_floor (show 0 ≤ D+E+1 by positivity) hn tk
  exact le_trans (by unfold softProfile; dsimp only [d]; linarith only [upper]) lower

theorem ordinary_all_subset_compact {m K : ℕ} (km : K ≤ m) {a : ℝ} (ap : 0 < a)
    (b : ℕ → ℝ) : ordinaryEarlyComparison m m b ⊆ ordinaryCompactComparison K a m b := by
  intro v hv
  refine ⟨fun k kp le => hv k kp (le.trans km),?_⟩
  intro k hk le
  exact hv k (Nat.cast_pos.mp ((mul_pos ap (by positivity)).trans_le hk)) le

theorem slope_middle_loss_subset {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P) {m K j : ℕ} (width : exp (j:ℝ) ≤ K) {M D η E : ℝ}
    (mp : 0 < M) (lim : (m:ℝ) ≤ M) (dp : 0 ≤ D) (ep : 0 ≤ E) (hn : 0 ≤ η) (hu : η ≤ 1/2)
    (F : PermanentSample Ω m → ArrayPair m) (b : ℕ → ℝ) {R : ℝ} (rn : 0 ≤ R)
    (bound : ∀ k ≤ m, b k ≤ k + R*k*sqrt M) :
    let T := log ((m:ℝ)+1)
    let X := fun y (z : PermanentSample Ω m) => J (interior T (log y)) z.1.1.1
    let proj := fun z : PermanentSample Ω m => z.1.1.1
    (F ⁻¹' ordinaryCompactComparison K (exp (-(j:ℝ))) m b) \ (F ⁻¹' ordinaryEarlyComparison m m b) ⊆
      integerCouplingBad m η E (actualUnscaledSign M F) X ∪
        (proj ⁻¹' ordinaryIntegerTube J T D η (D+(E+R)+1) j) := by
  intro T X proj
  rintro z ⟨⟨early,late⟩,fail⟩
  change ¬∀ k : ℕ, 0 < k → k ≤ m → b k ≤ rdgap k (F z) at fail
  push Not at fail
  obtain ⟨k,kp,km,bad⟩ := fail
  have left : K < k := lt_of_not_ge (fun le => bad.not_ge (early k kp le))
  have right : (k : ℝ) < exp (-(j:ℝ)) * ((m:ℝ)+1) :=
    lt_of_not_ge (fun le => bad.not_ge (late k le km))
  have tk : log (k:ℝ) ∈ Icc 0 T := by
    have le : (k:ℝ) ≤ m := Nat.cast_le.mpr km
    exact ⟨log_nonneg (by exact_mod_cast kp),log_le_log (by exact_mod_cast kp) (by linarith only [le])⟩
  by_cases large : z ∈ integerCouplingBad m η E (actualUnscaledSign M F) X
  · exact Or.inl large
  refine Or.inr ⟨k,tk,missed_cut_depth width kp left right,?_⟩
  let d := endDepth T (log (k:ℝ))
  let shift := sqrt (k:ℝ)*R*exp (-η*d)
  have low : -1 ≤ actualUnscaledSign M F k z + shift := by
    rw [← sub_le_iff_le_add]
    apply (le_div_iff₀ (by positivity : 0 < 2*M)).mpr
    have comp : R*k*sqrt M ≤ 2*M*shift := physical_slope_bound kp km rn lim hn hu
    have size := (Nat.cast_le.mpr km).trans lim
    linarith only [bad,bound k km,comp,size,mp]
  have near : |sqrt (k:ℝ) * J (interior T (log k)) (proj z) - actualUnscaledSign M F k z| ≤
      sqrt (k:ℝ) * E * exp (-η*d) :=
    le_of_not_gt fun h => large ⟨k,kp,km.trans (Nat.le_succ m),h⟩
  apply missed_cut_contact kp tk dp (add_nonneg ep rn) hn hu low
  have nn : 0 ≤ shift := by unfold shift; positivity
  change |sqrt (k:ℝ) * J (interior T (log k)) (proj z) - (_ + shift)| ≤
    sqrt (k:ℝ) * (E+R) * exp (-η*d)
  rw [← sub_sub]
  exact (abs_sub _ _).trans (by rw [abs_of_nonneg nn]; unfold shift; linarith only [near])

#print axioms slope_middle_loss_subset

theorem ordinary_middle_loss_subset {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P) {m K j : ℕ} (width : exp (j:ℝ) ≤ K) {M D η E : ℝ}
    (mp : 0 < M) (lim : (m:ℝ) ≤ M) (dp : 0 ≤ D) (ep : 0 ≤ E) (hn : 0 ≤ η) (hu : η ≤ 1/2)
    (F : PermanentSample Ω m → ArrayPair m) (b : ℕ → ℝ) (bound : ∀ k ≤ m, |b k| ≤ k) :
    let T := log ((m:ℝ)+1)
    let X := fun y (z : PermanentSample Ω m) => J (interior T (log y)) z.1.1.1
    let proj := fun z : PermanentSample Ω m => z.1.1.1
    (F ⁻¹' ordinaryCompactComparison K (exp (-(j:ℝ))) m b) \ (F ⁻¹' ordinaryEarlyComparison m m b) ⊆
      integerCouplingBad m η E (actualUnscaledSign M F) X ∪
        (proj ⁻¹' ordinaryIntegerTube J T D η (D+E+1) j) := by
  have cap : ∀ k ≤ m, b k ≤ k + (0:ℝ)*k*sqrt M := fun k hk => by
    simpa using (le_abs_self (b k)).trans (bound k hk)
  simpa only [add_zero] using slope_middle_loss_subset J width mp lim dp ep hn hu F b (le_refl 0) cap

#print axioms ordinary_middle_loss_subset
end KiwiLean.R007.Gaussian
