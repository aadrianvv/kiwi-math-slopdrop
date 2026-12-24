import KiwiLean.R404.TriangularWindowProfile
import KiwiLean.R404.TriangularDyadicBounds

/-! R404 §5: use the last dyadic scale below the actual real scale R
to derive (10) from (9) on finite shells and its terminal version. -/

noncomputable section

open Set Filter
open scoped Topology BoundedContinuousFunction

namespace KiwiLean.R404.Triangular

/-- The two Fourier inputs of §5, stated for actual shell probabilities.
The terminal estimate intentionally does not assume the small-shell power
cutoff. Constants may depend on the path and derivative order. -/
def HasWindowShellEstimates {lam : ℝ} (P : NearCriticalSpatialPath lam) : Prop :=
  ∀ j : ℕ, ∃ D C Ctop : ℝ, 0 ≤ D ∧ 0 ≤ C ∧ 0 ≤ Ctop ∧
    0 < volumeExponent*D-(armExponent+volumeExponent*(1+(j:ℝ))) ∧
    ∀ᶠ R : ℝ in atTop, ∀ N : ℕ, (2:ℝ)^N ≤ R → R < (2:ℝ)^(N+1) →
    ∀ n : ℕ, 2 ≤ n →
      (∀ k < N,
        |diff j (shellMass (P.p R) ((2:ℝ)^k)) n| ≤
          C * ((2:ℝ)^k)^(-(armExponent+volumeExponent*(1+(j:ℝ)))) *
            min 1 ((((2:ℝ)^k)^volumeExponent/(n:ℝ))^D)) ∧
      |diff j (lastShellMass (P.p R) ((2:ℝ)^N)) n| ≤
        Ctop * ((2:ℝ)^N)^(-(armExponent+volumeExponent*(1+(j:ℝ))))

theorem hasWindowEq10_of_shellEstimates {lam a b : ℝ} (ha : 0 < a)
    (P : NearCriticalSpatialPath lam) (h : HasWindowShellEstimates P) :
    HasWindowEq10 P a b := by
  intro j
  obtain ⟨D,C,Ctop,hD,hC,hCtop,gap,shell⟩ := h j
  let e := armExponent+volumeExponent*(1+(j:ℝ))
  have he : 0 ≤ e := by
    dsimp [e]
    have hn : 0 ≤ (j:ℝ) := Nat.cast_nonneg _
    norm_num [armExponent,volumeExponent]
    linarith
  let δ := a/2
  have hd : 0 < δ := half_pos ha
  let B := C/δ^D * (1-(1/2:ℝ)^(volumeExponent*D-e))⁻¹ + Ctop
  have hB : 0 ≤ B := by
    have H := Real.rpow_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
      (show 0 < volumeExponent*D-e from gap)
    exact add_nonneg
      (mul_nonneg (div_nonneg hC (Real.rpow_nonneg hd.le _)) (inv_nonneg.mpr (sub_nonneg.mpr H.le))) hCtop
  refine ⟨2^e*B,mul_nonneg (Real.rpow_nonneg (by norm_num) _) hB,?_⟩
  have pow' : Tendsto (fun R : ℝ => R^volumeExponent) atTop atTop :=
    tendsto_rpow_atTop (by norm_num [volumeExponent])
  have lower : ∀ᶠ R : ℝ in atTop, (3/a : ℝ) ≤ R^volumeExponent :=
    pow'.eventually (eventually_ge_atTop _)
  filter_upwards [eventually_ge_atTop (1:ℝ), lower, shell] with R hR hLow hs n hlo _hhi
  have hRp : 0 < R := zero_lt_one.trans_le hR
  have h3 : 3 ≤ R^volumeExponent*a := (div_le_iff₀ ha).mp hLow
  have hN3 : 3 ≤ ⌊R^volumeExponent*a⌋₊ := Nat.le_floor h3
  have hn : 2 ≤ n := (by decide : 2 ≤ 3).trans (hN3.trans hlo)
  have hlo' : (⌊R^volumeExponent*a⌋₊ : ℝ) ≤ (n:ℝ) := by exact_mod_cast hlo
  have hFloor : R^volumeExponent*a < (n:ℝ)+1 :=
    (Nat.lt_floor_add_one _).trans_le (add_le_add hlo' le_rfl)
  have hWnd : δ * R^volumeExponent ≤ (n:ℝ) := by
    dsimp [δ]
    linarith only [hFloor,h3]
  obtain ⟨N,hloR,hhiR⟩ := exists_nat_pow_near hR (by norm_num : (1:ℝ)<2)
  have h2 : 0 < (2:ℝ)^N := by positivity
  have hl : δ * ((2:ℝ)^N)^volumeExponent ≤ (n:ℝ) :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h2.le hloR (by norm_num [volumeExponent])) hd.le).trans hWnd
  obtain ⟨small,last⟩ := hs N hloR hhiR n hn
  have bd : |diff j (fullVolumeMass (P.p R)) n| ≤ B * ((2:ℝ)^N)^(-e) :=
    fullVolumeDiff_compact_window (P.p R) N j hn hd hD hC hl gap small last
  have hp : R^e ≤ (2*(2:ℝ)^N)^e := Real.rpow_le_rpow hRp.le
    (by simpa only [pow_succ,mul_comm] using hhiR.le) he
  rw [windowMassValue,abs_mul,abs_of_nonneg (Real.rpow_nonneg hRp.le _)]
  change R^e * |diff j (fullVolumeMass (P.p R)) n| ≤ 2^e*B
  calc
    _ ≤ R^e * (B * ((2:ℝ)^N)^(-e)) := mul_le_mul_of_nonneg_left bd (Real.rpow_nonneg hRp.le _)
    _ ≤ (2*(2:ℝ)^N)^e * (B * ((2:ℝ)^N)^(-e)) :=
      mul_le_mul_of_nonneg_right hp (mul_nonneg hB (Real.rpow_nonneg h2.le _))
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) h2.le,Real.rpow_neg h2.le]
      field_simp [(Real.rpow_pos_of_pos h2 e).ne']

/-- The actual local forward-difference profiles, with the two
shell inputs made explicit rather than assuming (10) separately. -/
theorem nearCritical_window_profile_of_shellEstimates {σ : Type*} [Nonempty σ] {lam a b : ℝ}
    (ha : 0 < a) (hab : a < b) (P : σ → NearCriticalSpatialPath lam)
    {B : ℝ} (htail : SpatialFiniteTailBound P B)
    (hgood : ∀ L : ℝ, ∃ K ≥ L, GoodSpatialCutoff P K)
    (eq9 : ∀ s, HasWindowShellEstimates (P s)) :
    ∃ F : ℕ → Icc a b →ᵇ ℝ, WindowDerivativeChain hab.le F ∧
      (∀ s z, Tendsto (fun R : ℝ =>
        finiteClusterAtomTest ((P s).p R) R (windowTentBCF z)) atTop
        (𝓝 (windowTentIntegral hab.le z (F 0)))) ∧
      ∀ s j, TendstoUniformly (fun R : ℝ => fun x : Icc a b =>
        windowMassValue ((P s).p R) R j ⌊R^volumeExponent*(x:ℝ)⌋₊) (F j) atTop :=
  nearCritical_window_profile_eq11 ha hab P htail hgood
    (fun s => hasWindowEq10_of_shellEstimates ha (P s) (eq9 s))

#print axioms hasWindowEq10_of_shellEstimates
#print axioms nearCritical_window_profile_of_shellEstimates

end KiwiLean.R404.Triangular

