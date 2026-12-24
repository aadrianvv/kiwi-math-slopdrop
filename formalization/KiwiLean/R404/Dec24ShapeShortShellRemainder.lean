import KiwiLean.R404.TriangularDyadicBounds

/-! K1613: at an exact macroscopic mass a small-radius remainder is
uniformly negligible, including for any spatially marked observable with a
bounded value on that atom. This needs only the already verified **scalar**
short-shell estimate. Hence one terminal marked shell suffices to obtain
asymptotic equicontinuity, without ever assuming local conditioning of a
vaguely convergent law. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Set Filter MeasureTheory Finset
open scoped ENNReal NNReal Classical Real BoundedContinuousFunction Topology

theorem dyadic_submass_power (p : Set.Icc (0:ℝ) 1) (N : ℕ) {n : ℕ} (hn : 2≤n)
    {D C : ℝ} (dp : 0≤D) (cp : 0≤C)
    (gap : 0 < volumeExponent*D-(armExponent+volumeExponent))
    (small : ∀k<N, |shellMass p ((2:ℝ)^k) n|≤C*((2:ℝ)^k)^(-(armExponent+volumeExponent))*
      min 1 ((((2:ℝ)^k)^volumeExponent/(n:ℝ))^D)) :
    |fullVolumeMass p n-lastShellMass p ((2:ℝ)^N) n| ≤
      (C*(1-(1/2:ℝ)^(volumeExponent*D-(armExponent+volumeExponent)))⁻¹)*
        ((2:ℝ)^N)^(-(armExponent+volumeExponent))*((((2:ℝ)^N)^volumeExponent/(n:ℝ))^D) := by
  let t := (2:ℝ)^N
  let u := fullVolumeMass p n-lastShellMass p t n
  let β := armExponent+volumeExponent
  have t0 : 0<t := by dsimp [t]; positivity
  have n0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have he : armExponent+volumeExponent*(1+((0:ℕ):ℝ))=β := by simp [β]
  have dec : u = (∑k∈range (N+1),reversedShellDiff p N 0 n k)+0 := by
    have e := diff_fullVolumeMass_eq_reversed_shells p N 0 hn
    change fullVolumeMass p n = _ + lastShellMass p t n at e
    dsimp [u]; linarith only [e]
  have a := dyadic_tail_of_terminal_envelope (d:=volumeExponent) (a:=armExponent) (C:=C) (Ctop:=0)
    0 (N+1) t0 n0 dp (he.symm ▸ gap) cp (le_refl 0) (reversedShellDiff p N 0 n) 0 u dec
  simp only [he,add_zero,zero_mul,abs_zero] at a
  apply a _ (le_refl 0)
  intro k hk
  have kn : k≤N := Nat.lt_succ_iff.mp (mem_range.mp hk)
  by_cases h : k=0
  · rw [reversedShellDiff,ite_eq_left h,abs_zero]
    positivity
  · change |reversedShellDiff p N 0 n k| ≤ C*(t*(1/2:ℝ)^k)^(-β) * _
    rw [reversedShellDiff,ite_eq_right h]
    dsimp only [t]
    rw [dyadic_radius_reverse N k kn]
    exact small (N-k) (by omega)

theorem submass_scale {r R v δ η d β D : ℝ} (rp : 0<r) (Rp : 0<R) (vp : 0<v) (δp : 0<δ)
    (hp : r≤η*R) (hv : δ*R^d≤v) (dp : 0≤D) (q : 0≤d*D-β) :
    R^β*(r^(-β)*(r^d/v)^D) ≤ η^(d*D-β)/δ^D := by
  have hp0 : 0<δ*R^d := mul_pos δp (Real.rpow_pos_of_pos Rp _)
  have hdiv : r^d/v ≤ r^d/(δ*R^d) :=
    div_le_div_of_nonneg_left (Real.rpow_nonneg rp.le _) hp0 hv
  calc
    _ ≤ R^β*(r^(-β)*(r^d/(δ*R^d))^D) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hdiv dp) (Real.rpow_nonneg rp.le _)) (Real.rpow_nonneg Rp.le _)
    _ = (r/R)^(d*D-β)/δ^D := by
      rw [Real.div_rpow (Real.rpow_nonneg rp.le _) hp0.le,Real.mul_rpow δp.le (Real.rpow_nonneg Rp.le _),
        ←Real.rpow_mul rp.le,←Real.rpow_mul Rp.le,Real.div_rpow rp.le Rp.le,Real.rpow_sub rp,
        Real.rpow_sub Rp,Real.rpow_neg rp.le]
      field_simp [(Real.rpow_pos_of_pos Rp (d*D)).ne',(Real.rpow_pos_of_pos Rp β).ne',
        (Real.rpow_pos_of_pos rp β).ne',(Real.rpow_pos_of_pos δp D).ne']
    _ ≤ _ := div_le_div_of_nonneg_right
      (Real.rpow_le_rpow (div_nonneg rp.le Rp.le) ((div_le_iff₀ Rp).mpr hp) q)
      (Real.rpow_nonneg δp.le _)

#print axioms dyadic_submass_power
#print axioms submass_scale
end KiwiLean.R404.Triangular
end
