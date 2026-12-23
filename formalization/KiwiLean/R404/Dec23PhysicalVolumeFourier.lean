import KiwiLean.R404.Dec23PhysicalDyadicShells
import KiwiLean.R404.TriangularDyadicBounds

/-! No (weak or strong) scaling limit and no upper volume cutoff are needed.
The Fourier bounds for the actual finite shells and the *entire* terminal shell
sum for every volume beyond a fixed fraction of R^(91/48). -/
noncomputable section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
namespace KiwiLean.R404.Triangular
open RectangleCrossing

theorem physical_fisher_upper_volume (face:SimpleOuterFaceBoundary) (sides:∀s:ℕ,0<s→CrosscutTwoSides s)
    (p:ℝ→Icc (0:ℝ) 1) (geo:FisherGeometry p) (j:ℕ) {a:ℝ} (ha:0<a):
    ∃ B:ℝ,0≤B ∧ ∀ᶠ R:ℝ in atTop, ∀ n:ℕ, ⌊R^volumeExponent*a⌋₊≤n →
      R^(armExponent+volumeExponent*(1+(j:ℝ)))*|diff j (fullVolumeMass (p R)) n|≤B := by
  let D:ℝ:=(j:ℝ)+3
  have hD:0≤D:=by unfold D;positivity
  have gap:0<volumeExponent*D-(armExponent+volumeExponent*(1+(j:ℝ))):=by
    dsimp only [D,volumeExponent,armExponent]
    ring_nf
    norm_num
  obtain ⟨C,Ctop,hC,hCtop,shell⟩:=dyadic_lattice_laws_of_fisher face sides p geo j D hD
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
  filter_upwards [eventually_ge_atTop (1:ℝ), lower, shell] with R hR hLow hs n hlo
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
  have bd : |diff j (fullVolumeMass (p R)) n| ≤ B * ((2:ℝ)^N)^(-e) :=
    fullVolumeDiff_compact_window (p R) N j hn hd hD hC hl gap small last
  have hp : R^e ≤ (2*(2:ℝ)^N)^e := Real.rpow_le_rpow hRp.le
    (by simpa only [pow_succ,mul_comm] using hhiR.le) he

  change R^e * |diff j (fullVolumeMass (p R)) n| ≤ 2^e*B
  calc
    _ ≤ R^e * (B * ((2:ℝ)^N)^(-e)) := mul_le_mul_of_nonneg_left bd (Real.rpow_nonneg hRp.le _)
    _ ≤ (2*(2:ℝ)^N)^e * (B * ((2:ℝ)^N)^(-e)) :=
      mul_le_mul_of_nonneg_right hp (mul_nonneg hB (Real.rpow_nonneg h2.le _))
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) h2.le,Real.rpow_neg h2.le]
      field_simp [(Real.rpow_pos_of_pos h2 e).ne']


/-- The diagonal has *exact* n after scaling, not an interpolation or a subsequence. -/
theorem physical_fisher_cardinal_difference (face:SimpleOuterFaceBoundary) (sides:∀s:ℕ,0<s→CrosscutTwoSides s)
    (p:ℝ→Icc (0:ℝ) 1) (geo:FisherGeometry p) (j:ℕ):
    ∃ B:ℝ,0≤B ∧ ∀ᶠ n:ℕ in atTop,
      (n:ℝ)^(1+5/91+(j:ℝ))*|diff j (fullVolumeMass (p ((n:ℝ)^(1/volumeExponent)))) n|≤B:=by
  obtain ⟨B,hB,large⟩:=physical_fisher_upper_volume face sides p geo j (a:=1) zero_lt_one
  have grow:Tendsto (fun n:ℕ=>(n:ℝ)^(1/volumeExponent)) atTop atTop:=
    (tendsto_rpow_atTop (by norm_num [volumeExponent] : (0:ℝ)<1/volumeExponent)).comp tendsto_natCast_atTop_atTop
  refine ⟨B,hB,?_⟩
  filter_upwards [grow.eventually large,eventually_gt_atTop (0:ℕ)] with n H hn
  have card : ((n:ℝ)^(1/volumeExponent))^volumeExponent = n := by
    rw [←Real.rpow_mul (Nat.cast_nonneg _),div_mul_cancel₀ _ (by norm_num [volumeExponent]),Real.rpow_one]
  have bd := H n (by rw [card,mul_one,Nat.floor_natCast])
  rw [←Real.rpow_mul (Nat.cast_nonneg _)] at bd
  rw [show (1+5/91+(j:ℝ))=1/volumeExponent*(armExponent+volumeExponent*(1+(j:ℝ))) by
    norm_num [volumeExponent,armExponent]
    ring]
  exact bd

#print axioms physical_fisher_upper_volume
#print axioms physical_fisher_cardinal_difference
end KiwiLean.R404.Triangular
