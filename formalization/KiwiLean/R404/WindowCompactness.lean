import KiwiLean.R404.InterpolationModulus
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.Sequences

/-! R404 §5: compactness of the actual scaled piecewise-affine volume
grid profiles, on a fixed compact positive window. Bounds on two
successive difference orders suffice. -/

open Filter Set
open scoped Topology BoundedContinuousFunction

namespace KiwiLean.R404

theorem interpolation_abs_le {M C A x : ℝ} (hM : 0 < M) (hx : 0 ≤ x)
    (j : ℕ) (q : ℕ → ℝ)
    (low : |scaled M C j q ⌊M*x⌋₊| ≤ A)
    (high : |scaled M C j q (⌊M*x⌋₊+1)| ≤ A) :
    |flooredInterpolation M C j q x| ≤ A := by
  let k := ⌊M*x⌋₊
  let τ : ℝ := M*x-k
  have τ0 : 0 ≤ τ := sub_nonneg.mpr (Nat.floor_le (mul_nonneg hM.le hx))
  have τ1 : τ ≤ 1 := by
    have hh := Nat.lt_floor_add_one (M*x)
    dsimp [τ,k]
    linarith
  have eq : flooredInterpolation M C j q x =
      (1-τ) * scaled M C j q k + τ * scaled M C j q (k+1) := by
    unfold flooredInterpolation gridCell
    dsimp [τ,k]
    ring
  rw [eq]
  calc
    _ ≤ |(1-τ) * scaled M C j q k| + |τ * scaled M C j q (k+1)| := abs_add_le ..
    _ = (1-τ) * |scaled M C j q k| + τ * |scaled M C j q (k+1)| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr τ1), abs_of_nonneg τ0]
    _ ≤ (1-τ)*A + τ*A := add_le_add
      (mul_le_mul_of_nonneg_left low (sub_nonneg.mpr τ1))
      (mul_le_mul_of_nonneg_left high τ0)
    _ = A := by ring

noncomputable def windowProfile {a b : ℝ} (M C : ℝ) (j : ℕ) (q : ℕ → ℝ)
    (h : Continuous (fun x : Icc a b => flooredInterpolation M C j q x)) :
    Icc a b →ᵇ ℝ := by
  letI : CompactSpace (Icc a b) := isCompact_iff_compactSpace.1 isCompact_Icc
  exact BoundedContinuousFunction.mkOfCompact ⟨_,h⟩

theorem window_profiles_compact {a b A : ℝ} (ha : 0 ≤ a) (B : NNReal)
    (j : ℕ) (M C : ℕ → ℝ) (q : ℕ → ℕ → ℝ) (hM : ∀ i, 0 < M i)
    (vals : ∀ i k, ⌊M i*a⌋₊ ≤ k → k ≤ ⌊M i*b⌋₊+1 →
      |scaled (M i) (C i) j (q i) k| ≤ A)
    (slopes : ∀ i k, ⌊M i*a⌋₊ ≤ k → k ≤ ⌊M i*b⌋₊ →
      |scaled (M i) (C i) (j+1) (q i) k| ≤ (B : ℝ)) :
    ∃ (F : ℕ → Icc a b →ᵇ ℝ),
      (∀ i x, F i x = flooredInterpolation (M i) (C i) j (q i) (x : ℝ)) ∧
        IsCompact (closure (range F)) := by
  let _ : CompactSpace (Icc a b) := isCompact_iff_compactSpace.1 isCompact_Icc
  have ordered (i : ℕ) (x y : Icc a b) (hxy : (x : ℝ) ≤ y) :
      dist (flooredInterpolation (M i) (C i) j (q i) x)
        (flooredInterpolation (M i) (C i) j (q i) y) ≤
          (B : ℝ) * dist x y := by
    rw [Subtype.dist_eq, dist_comm (x : ℝ), Real.dist_eq (y : ℝ),
      abs_of_nonneg (sub_nonneg.mpr hxy), dist_comm, Real.dist_eq]
    exact interpolation_modulus (hM i) (ha.trans x.2.1) hxy j (q i)
      (fun k hk hk' => slopes i k
        ((Nat.floor_mono (mul_le_mul_of_nonneg_left x.2.1 (hM i).le)).trans hk)
        (hk'.trans (Nat.floor_mono (mul_le_mul_of_nonneg_left y.2.2 (hM i).le))))
  have lip (i : ℕ) : LipschitzWith B
      (fun x : Icc a b => flooredInterpolation (M i) (C i) j (q i) x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rcases le_total (x : ℝ) (y : ℝ) with h | h
    · exact ordered i x y h
    · simpa only [dist_comm] using ordered i y x h
  let F (i : ℕ) : Icc a b →ᵇ ℝ :=
    windowProfile (M i) (C i) j (q i) (lip i).continuous
  have lF (i : ℕ) : LipschitzWith B (F i) := lip i
  have inR (i : ℕ) (x : Icc a b) : F i x ∈ Icc (-A) A := by
    have h1 := Nat.floor_mono (mul_le_mul_of_nonneg_left x.2.1 (hM i).le)
    have h2 := Nat.floor_mono (mul_le_mul_of_nonneg_left x.2.2 (hM i).le)
    exact abs_le.mp (interpolation_abs_le (hM i) (ha.trans x.2.1) j (q i)
      (vals i _ h1 (h2.trans (Nat.le_succ _)))
      (vals i _ (h1.trans (Nat.le_succ _)) (Nat.succ_le_succ h2)))
  have eqct : Equicontinuous (fun f : range F => (f.1 : Icc a b → ℝ)) :=
    (LipschitzWith.uniformEquicontinuous _ B
      (fun ⟨f,i,hi⟩ => hi ▸ lF i)).equicontinuous
  have cp := BoundedContinuousFunction.arzela_ascoli (Icc (-A) A) isCompact_Icc (range F)
    (fun f x ⟨i,hi⟩ => hi ▸ inR i x) eqct
  exact ⟨F, fun _ _ => rfl, cp⟩

theorem window_profiles_subseq {a b A : ℝ} (ha : 0 ≤ a) (B : NNReal)
    (j : ℕ) (M C : ℕ → ℝ) (q : ℕ → ℕ → ℝ) (hM : ∀ i, 0 < M i)
    (vals : ∀ i k, ⌊M i*a⌋₊ ≤ k → k ≤ ⌊M i*b⌋₊+1 →
      |scaled (M i) (C i) j (q i) k| ≤ A)
    (slopes : ∀ i k, ⌊M i*a⌋₊ ≤ k → k ≤ ⌊M i*b⌋₊ →
      |scaled (M i) (C i) (j+1) (q i) k| ≤ (B : ℝ)) :
    ∃ (g : Icc a b →ᵇ ℝ) (sub : ℕ → ℕ), StrictMono sub ∧
      TendstoUniformly
        (fun i (x : Icc a b) => flooredInterpolation (M (sub i)) (C (sub i)) j (q (sub i)) x)
        g atTop := by
  obtain ⟨F, hF, cp⟩ := window_profiles_compact ha B j M C q hM vals slopes
  obtain ⟨g, -, sub, strict, lim⟩ := cp.tendsto_subseq
    (fun i => subset_closure (mem_range_self i))
  refine ⟨g, sub, strict, ?_⟩
  have punif := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp lim
  have hseq : (fun i (x : Icc a b) =>
      flooredInterpolation (M (sub i)) (C (sub i)) j (q (sub i)) x) =
        (fun i => (F (sub i) : Icc a b → ℝ)) := by
    funext i x
    exact (hF (sub i) x).symm
  rw [hseq]
  exact punif

#print axioms interpolation_abs_le
#print axioms window_profiles_compact
#print axioms window_profiles_subseq

end KiwiLean.R404
