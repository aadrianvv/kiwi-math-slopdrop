import KiwiLean.R404.TriangularEuclideanShortcut

/-! R404 SHORTCUTS §2: instantiate the exact grid and annulus radii
at mesh 1/R. The simultaneous bad-detour probability has the
stated O_η(δ^β) power uniformly as soon as the mesh is finer than δ. -/

noncomputable section

open Set Relation Function SimpleGraph MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Classical BigOperators

namespace KiwiLean.R404.Triangular

def shortcutWindowCells (R W : ℝ) : ℕ := ⌈2*R*W⌉₊
def shortcutGridCells (R δ : ℝ) : ℕ := ⌈2*R*δ⌉₊
def shortcutTestCells (R η : ℝ) : ℕ := ⌊R*η/16⌋₊
def shortcutSearchCells (R η : ℝ) : ℕ := ⌊R*η/4⌋₊

theorem measureReal_euclideanBadShortcut_delta_power {R W δ γ d η : ℝ}
    (p : Set.Icc (0 : ℝ) 1) (hR : 0 < R) (hδ : 0 < δ) (hMesh : 1 ≤ R*δ)
    (hδsmall : δ ≤ η/256) (hηW : η ≤ W) (hηγ : η ≤ γ) (hηd : η ≤ d)
    {C β : ℝ} (hC : 0 ≤ C) (hβ : 0 < β)
    (hSix : ∀ c : Site,
      (siteLaw p).real {ω | AnnularShortcutSixArms ω c (2*shortcutGridCells R δ+1) (shortcutTestCells R η)} ≤
        C * (((2*shortcutGridCells R δ+1 : ℕ) : ℝ)/(shortcutTestCells R η : ℝ))^(2+β)) :
    (siteLaw p).real (euclideanBadShortcutEvent R W δ γ d η) ≤
      (25*C*(3 : ℝ)^(2+β)*(96*W/η)^2*(96/η)^β)*δ^β := by
  let B := shortcutWindowCells R W
  let s := shortcutGridCells R δ
  let t := shortcutTestCells R η
  let T := shortcutSearchCells R η
  have hη : 0 < η := by linarith only [hδ,hδsmall]
  have hW : 0 < W := hη.trans_le hηW
  have hScaledδ := mul_le_mul_of_nonneg_left hδsmall hR.le
  have hScaledW := mul_le_mul_of_nonneg_left hηW hR.le
  have hScaledγ := mul_le_mul_of_nonneg_left hηγ hR.le
  have hScaledd := mul_le_mul_of_nonneg_left hηd hR.le
  have hLarge : 256 ≤ R*η := by nlinarith only [hScaledδ,hMesh]
  have hs₀ : 2*R*δ ≤ (s : ℝ) := Nat.le_ceil _
  have hs₁ : (s : ℝ) < 2*R*δ+1 := Nat.ceil_lt_add_one (by positivity)
  have hs' : (s : ℝ) ≤ 3*(R*δ) := by linarith only [hs₁,hMesh]
  have hB₀ : 2*R*W ≤ (B : ℝ) := Nat.le_ceil _
  have hB₁ : (B : ℝ) < 2*R*W+1 := Nat.ceil_lt_add_one (by positivity)
  have hB' : (B : ℝ) ≤ 3*(R*W) := by linarith only [hB₁,hLarge,hScaledW]
  have ht₀ : (t : ℝ) ≤ R*η/16 := Nat.floor_le (by positivity)
  have ht₁ : R*η/16 < (t : ℝ)+1 := Nat.lt_floor_add_one _
  have ht' : R*η/32 ≤ (t : ℝ) := by linarith only [ht₁,hLarge]
  have hT₀ : (T : ℝ) ≤ R*η/4 := Nat.floor_le (by positivity)
  have hT₁ : R*η/4 < (T : ℝ)+1 := Nat.lt_floor_add_one _
  have hsPos : 0 < s := by exact_mod_cast (show (0 : ℝ) < (s : ℝ) by linarith only [hs₀,hMesh])
  have hsB : s ≤ B := by exact_mod_cast (show (s : ℝ) ≤ (B : ℝ) by nlinarith only [hs',hScaledδ,hScaledW,hB₀])
  have hst : 2*s+1 < t := by
    exact_mod_cast (show (2 : ℝ)*(s : ℝ)+1 < (t : ℝ) by nlinarith only [hs',ht',hScaledδ,hLarge])
  have htT : t+1 ≤ T := by
    exact_mod_cast (show (t : ℝ)+1 ≤ (T : ℝ) by linarith only [ht₀,hT₁,hLarge])
  have hγ' : 2*((t+s : ℕ) : ℝ) < R*γ := by
    push_cast
    nlinarith only [ht₀,hs',hLarge,hScaledδ,hScaledγ]
  have hd' : 4*((t+s : ℕ) : ℝ) < R*d := by
    push_cast
    nlinarith only [ht₀,hs',hLarge,hScaledδ,hScaledd]
  have hη' : 2*((T+s : ℕ) : ℝ) ≤ R*η := by
    push_cast
    nlinarith only [hT₀,hs',hScaledδ,hLarge]
  have hδd : δ ≤ d/2 := by linarith only [hδsmall,hηd,hη]
  have hUB := measureReal_euclideanBadShortcut_power p hR
    (show 2*(R*W) ≤ (B : ℝ) by linarith only [hB₀])
    (show 2*(R*δ) ≤ (s : ℝ) by linarith only [hs₀])
    hγ' hd' hδd hη' hsPos hsB hst htT hC hβ (fun i => hSix (shortcutGridCenter s i.val))
  have htPos : 0 < (t : ℝ) := (div_pos (mul_pos hR hη) (by norm_num)).trans_le ht'
  have hRatioB : (B : ℝ)/(t : ℝ) ≤ 96*W/η := by
    have H := mul_le_mul_of_nonneg_left ht' (show 0 ≤ 96*W/η by positivity)
    have hEq : 96*W/η*(R*η/32) = 3*(R*W) := by field_simp [hη.ne']; ring
    rw [hEq] at H
    exact (div_le_iff₀ htPos).mpr (hB'.trans H)
  have hRatioS : (s : ℝ)/(t : ℝ) ≤ 96*δ/η := by
    have H := mul_le_mul_of_nonneg_left ht' (show 0 ≤ 96*δ/η by positivity)
    have hEq : 96*δ/η*(R*η/32) = 3*(R*δ) := by field_simp [hη.ne']; ring
    rw [hEq] at H
    exact (div_le_iff₀ htPos).mpr (hs'.trans H)
  refine hUB.trans ?_
  have hPowerS := Real.rpow_le_rpow (show 0 ≤ (s : ℝ)/(t : ℝ) by positivity) hRatioS hβ.le
  have hPowerB := (sq_le_sq₀ (show 0 ≤ (B : ℝ)/(t : ℝ) by positivity)
    (show 0 ≤ 96*W/η by positivity)).2 hRatioB
  have hA : 0 ≤ 25*C*(3 : ℝ)^(2+β) := by positivity
  calc
    _ ≤ 25*C*(3 : ℝ)^(2+β)*(96*W/η)^2*(96*δ/η)^β :=
      mul_le_mul (mul_le_mul_of_nonneg_left hPowerB hA) hPowerS (by positivity) (by positivity)
    _ = _ := by
      rw [show 96*δ/η = (96/η)*δ by ring,Real.mul_rpow (by positivity) hδ.le]
      ring

#print axioms measureReal_euclideanBadShortcut_delta_power

end KiwiLean.R404.Triangular
