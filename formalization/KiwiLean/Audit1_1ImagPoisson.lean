module

public import KiwiLean.Audit1_1Sampling
public import KiwiLean.Audit1_1Shells
import KiwiLean.Audit1_1Modulation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Ring

/-! Reindexing the four odd period-eight modes in each coordinate into a single
shifted frequency lattice. -/

@[expose] public section
namespace KiwiLean.Audit1_1

open Finset

private def oddMode (r : Fin 4) : ℤ := 2*(r.val:ℤ)+1

private theorem oddMode_bounds (r : Fin 4) : 0 < oddMode r ∧ oddMode r < 8 := by
  have hr := r.isLt
  unfold oddMode
  omega

private def oddFrequencyEquiv : Fin 4 × ℤ ≃ ℤ where
  toFun p := 4*p.2-(p.1.val:ℤ)-1
  invFun a := (⟨(3-a%4).toNat, by omega⟩, a/4+1)
  left_inv := by
    rintro ⟨r,k⟩
    apply Prod.ext
    · apply Fin.ext
      change (3-(4*k-(r.val:ℤ)-1)%4).toNat = r.val
      have hr := r.isLt
      omega
    · change (4*k-(r.val:ℤ)-1)/4+1 = k
      have hr := r.isLt
      omega
  right_inv a := by
    change 4*(a/4+1)-(((3-a%4).toNat:ℕ):ℤ)-1 = a
    omega

private def oddFrequencyPairEquiv : ((Fin 4 × Fin 4) × (ℤ × ℤ)) ≃ ℤ × ℤ :=
  (Equiv.prodProdProdComm (Fin 4) (Fin 4) ℤ ℤ).trans
    (Equiv.prodCongr oddFrequencyEquiv oddFrequencyEquiv)

private theorem imagWeight1_oddFrequency (r : Fin 4) (k : ℤ) :
    imagWeight1 (oddFrequencyEquiv (r,k)) = (-1:ℂ)^k * imagFrame (oddMode r) := by
  let a := oddFrequencyEquiv (r,k)
  have ha : a = 4*k-(r.val:ℤ)-1 := rfl
  have hbounds := oddMode_bounds r
  have hlinear : 2*a+1+oddMode r = 8*k := by
    rw [ha]
    unfold oddMode
    ring
  have hs : (-(2*a+1))%8 = oddMode r := by omega
  have hk : (2*a+1+oddMode r)/8 = k := by omega
  change imagWeight1 a = _
  simp only [imagWeight1, hs, hk]

private theorem compact_modes
    (f : (Fin 4 × Fin 4) → (ℤ × ℤ) → ℂ) (g : (ℤ × ℤ) → ℂ)
    (hs : ∀ p, Summable (f p))
    (he : ∀ p a, f p a = g (oddFrequencyPairEquiv (p,a))) :
    (∑ p : Fin 4 × Fin 4, ∑' a : ℤ × ℤ, f p a) = ∑' a : ℤ × ℤ, g a := by
  let F := fun x : (Fin 4 × Fin 4) × (ℤ × ℤ) => f x.1 x.2
  have hF : Summable F := by
    refine summable_norm_iff.mp ((summable_prod_of_nonneg (fun p => norm_nonneg (F p))).mpr ?_)
    exact ⟨fun p => (hs p).norm, Summable.of_finite⟩
  calc
    _ = ∑' x : (Fin 4 × Fin 4) × (ℤ × ℤ), F x := by rw [hF.tsum_prod, tsum_fintype]
    _ = _ := by
      change (∑' x : (Fin 4 × Fin 4) × (ℤ × ℤ), f x.1 x.2) = _
      exact (tsum_congr fun x : (Fin 4 × Fin 4) × (ℤ × ℤ) =>
        he x.1 x.2).trans (oddFrequencyPairEquiv.tsum_eq g)

private def modePair (p : Fin 4 × Fin 4) : ℤ × ℤ := (oddMode p.1, oddMode p.2)

private noncomputable def framePair (p : Fin 4 × Fin 4) : ℂ :=
  imagFrame (oddMode p.1) * imagFrame (oddMode p.2)

private theorem modeRadius_eq_eighthRadius (p : Fin 4 × Fin 4) (a : ℤ × ℤ) :
    modeRadius (modePair p) a = eighthRadius (oddFrequencyPairEquiv (p,a)) := by
  unfold modeRadius eighthRadius
  apply congrArg Real.sqrt
  change ((a.1:ℝ)-(oddMode p.1:ℝ)/8)^2 + ((a.2:ℝ)-(oddMode p.2:ℝ)/8)^2 =
    (((4*a.1 - (p.1.val:ℤ) - 1 : ℤ):ℝ)/4+1/8)^2 +
      (((4*a.2 - (p.2.val:ℤ) - 1 : ℤ):ℝ)/4+1/8)^2
  unfold oddMode
  push_cast
  ring

private theorem compact_mode_eq (n : ℕ) (p : Fin 4 × Fin 4) (a : ℤ × ℤ) :
    framePair p * sampledFrequency 1 n (modePair p) a / 8 =
      imagWeight (oddFrequencyPairEquiv (p,a)) *
        (↑(diskTransform 1 n (eighthRadius (oddFrequencyPairEquiv (p,a))) / 8):ℂ) := by
  rw [sampledFrequency, modeRadius_eq_eighthRadius, Complex.ofReal_div, Complex.ofReal_ofNat,
    zpow_add₀ (by norm_num : (-1:ℂ) ≠ 0)]
  change
    framePair p * (((-1:ℂ)^a.1 * (-1:ℂ)^a.2) * (diskTransform 1 n
      (eighthRadius (oddFrequencyPairEquiv (p,a))):ℂ)) / 8 =
    imagWeight1 (oddFrequencyEquiv (p.1,a.1)) * imagWeight1 (oddFrequencyEquiv (p.2,a.2)) *
      ((diskTransform 1 n (eighthRadius (oddFrequencyPairEquiv (p,a))):ℂ) / 8)
  rw [imagWeight1_oddFrequency, imagWeight1_oddFrequency, framePair]
  ring

private theorem spatial_phase_of_modes (a : ℤ×ℤ)
    (hDFT : ∀ u : ℤ, Complex.I^(triangular (reflectedIndex u)) =
      ∑ r : Fin 4, imagFrame (oddMode r) * mode1 (oddMode r) u) :
    latticePhase Complex.I a = ∑ p : Fin 4 × Fin 4, framePair p * spatialMode (modePair p) a := by
  rw [latticePhase, pow_add, hDFT, hDFT, sum_mul_sum, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro s _
  dsimp [framePair,spatialMode,modePair]
  ring

private theorem imaginary_poisson_of_modes (P : ShiftedDiskPoisson) {n : ℕ} (hn : 9500 ≤ n)
    (hDFT : ∀ u : ℤ, Complex.I^(triangular (reflectedIndex u)) =
      ∑ r : Fin 4, imagFrame (oddMode r) * mode1 (oddMode r) u) :
    triangularMoment Complex.I 1 n =
      ∑' a : ℤ×ℤ, imagWeight a * (↑(diskTransform 1 n (eighthRadius a) / 8):ℂ) := by
  have hSpatial :
      (∑' a : ℤ×ℤ, latticePhase Complex.I a * (latticeDiskPower 1 n a:ℂ)) =
        ∑ p : Fin 4 × Fin 4,
          framePair p * (∑' a : ℤ×ℤ, spatialMode (modePair p) a * (latticeDiskPower 1 n a:ℂ)) := by
    calc
      _ = ∑' a : ℤ×ℤ, ∑ p : Fin 4 × Fin 4,
          framePair p * (spatialMode (modePair p) a * (latticeDiskPower 1 n a:ℂ)) := by
        apply tsum_congr
        intro a
        simp only [spatial_phase_of_modes a hDFT, sum_mul, mul_assoc]
      _ = _ := by
        rw [Summable.tsum_finsetSum (fun p _ =>
          (summable_weighted_latticeDiskPower (j:=1) (by decide) n (spatialMode (modePair p))).mul_left
            (framePair p))]
        simp only [tsum_mul_left]
  have hP (p : Fin 4 × Fin 4) :
      HasSum (sampledFrequency 1 n (modePair p))
        (∑' a : ℤ×ℤ, spatialMode (modePair p) a * (latticeDiskPower 1 n a:ℂ)) := by
    apply P 1 n (by decide) (by decide) hn (modePair p)
    · exact ne_of_gt (Int.emod_eq_of_lt (oddMode_bounds p.1).1.le
        (oddMode_bounds p.1).2 ▸ (oddMode_bounds p.1).1)
    · exact ne_of_gt (Int.emod_eq_of_lt (oddMode_bounds p.2).1.le
        (oddMode_bounds p.2).2 ▸ (oddMode_bounds p.2).1)
  rw [triangularMoment_eq_bilateral Complex.I (j:=1) (by decide), hSpatial, sum_div]
  norm_num only [pow_one, show (4:ℂ)*2=8 by norm_num]
  calc
    _ = ∑ p : Fin 4 × Fin 4,
        ∑' a : ℤ×ℤ, framePair p * sampledFrequency 1 n (modePair p) a / 8 := by
      apply sum_congr rfl
      intro p _
      rw [← (hP p).tsum_eq, tsum_div_const, tsum_mul_left]
    _ = _ := compact_modes _ _ (fun p => ((hP p).summable.mul_left _).div_const _)
      (compact_mode_eq n)

/-- Shifted disk sampling sends the imaginary triangular phase to the
odd eighth-grid in both coordinates. The sign at each shifted mode is
preserved in the coefficient `imagWeight`. -/
theorem imaginary_poisson (P : ShiftedDiskPoisson) {n : ℕ} (hn : 9500 ≤ n) :
    triangularMoment Complex.I 1 n =
      ∑' a : ℤ×ℤ, imagWeight a * (↑(diskTransform 1 n (eighthRadius a) / 8):ℂ) := by
  apply imaginary_poisson_of_modes P hn
  intro u
  rw [← zpow_natCast, triangular_reflected_int]
  change Complex.I^triangularInt u = _
  rw [imag_phase_dft_odd]
  apply sum_congr rfl
  intro r _
  apply congrArg (fun z => imagFrame (oddMode r) * z)
  unfold grid8Exp mode1
  apply congrArg (fun t : ℝ => Complex.exp ((t:ℂ)*Complex.I))
  unfold oddMode
  push_cast
  ring

#print axioms imaginary_poisson

end KiwiLean.Audit1_1
