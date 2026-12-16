import KiwiLean.R404.WindowCellIntegral
import KiwiLean.R404.WindowCompactness

/-! R404 §5: compact local profiles and convergence of scaled lattice
atom tests imply uniform convergence of the interpolated zeroth profile,
with the limit uniquely identified by its tent tests. The convergence
of the atom tests themselves is an input. -/

open Filter MeasureTheory Set Finset Function
open scoped Topology BoundedContinuousFunction

namespace KiwiLean.R404

theorem window_tendsto_of_atom_limits {a b : ℝ} (hab : a < b) (ha : 0 ≤ a)
    (M C : ℕ → ℝ) (q : ℕ → ℕ → ℝ) (hM : ∀ i, 0 < M i)
    (diverges : Tendsto M atTop atTop)
    {A : ℝ} {S : NNReal}
    (vals : ∀ i k, ⌊M i*a⌋₊ ≤ k → k ≤ ⌊M i*b⌋₊+1 → |scaled (M i) (C i) 0 (q i) k| ≤ A)
    (slopes : ∀ i k, ⌊M i*a⌋₊ ≤ k → k ≤ ⌊M i*b⌋₊ → |scaled (M i) (C i) 1 (q i) k| ≤ (S : ℝ))
    (target : WindowTent a b → ℝ)
    (atoms : ∀ z, ∃ (m n : ℕ → ℕ) (L massBound : ℝ),
      (∀ i, m i ≤ n i ∧ a ≤ (m i : ℝ)/(M i) ∧ (n i : ℝ)/(M i) ≤ b ∧
        Metric.closedBall z.1.1 z.1.2 ⊆ Icc ((m i : ℝ)/(M i)) ((n i : ℝ)/(M i))) ∧
      (∀ i, (((Finset.Ico (m i) (n i)).card : ℕ) : ℝ) ≤ L * M i) ∧
      (∀ i k, k ∈ Finset.Ico (m i) (n i) → 0 ≤ C i * q i k) ∧
      (∀ i, (∑ k ∈ Finset.Ico (m i) (n i), C i * q i k) ≤ massBound) ∧
      Tendsto (fun i => atomTest (M i) (Finset.Ico (m i) (n i))
        (fun k => C i*q i k) (tent z.1.1 z.1.2)) atTop (𝓝 (target z))) :
    ∃ F : Icc a b →ᵇ ℝ,
      TendstoUniformly (fun i (x : Icc a b) => flooredInterpolation (M i) (C i) 0 (q i) x) F atTop ∧
      ∀ z, windowTentIntegral hab.le z F = target z := by
  obtain ⟨u,actual,compact⟩ := window_profiles_compact ha S 0 M C q hM vals slopes
  have limits (z : WindowTent a b) : Tendsto (windowTentIntegral hab.le z ∘ u) atTop (𝓝 (target z)) := by
    obtain ⟨m,n,L,massBound,hcells,width,nonneg,mass,lim⟩ := atoms z
    let I (i : ℕ) := Finset.Ico (m i) (n i)
    have hSlope (i k : ℕ) (hk : k ∈ I i) :
        |scaled (M i) (C i) 1 (q i) k| ≤ (S : ℝ) := by
      obtain ⟨-,left,right,-⟩ := hcells i
      have lo : M i*a ≤ (m i : ℝ) := by simpa [mul_comm] using (le_div_iff₀ (hM i)).mp left
      have hi : (n i : ℝ) ≤ M i*b := by simpa [mul_comm] using (div_le_iff₀ (hM i)).mp right
      have hlo : ⌊M i*a⌋₊ ≤ m i := by
        exact Nat.lt_succ_iff.mp ((Nat.floor_lt (mul_nonneg (hM i).le ha)).mpr
          (lo.trans_lt (by simp)))
      exact slopes i k (hlo.trans (Finset.mem_Ico.mp hk).1)
        ((Finset.mem_Ico.mp hk).2.le.trans (Nat.le_floor hi))
    have conv := affine_tent_limit_of_atoms S.coe_nonneg z.2.1 M C I q hM diverges
      width hSlope nonneg mass lim
    have eq (i : ℕ) : affineTest (M i) (C i) (I i) (q i) (tent z.1.1 z.1.2) =
        windowTentIntegral hab.le z (u i) :=
      affineTest_eq_windowTentIntegral hab.le (hM i) (hcells i).1 (q i) z (u i)
        (actual i) (hcells i).2.1 (hcells i).2.2.1 (hcells i).2.2.2
    simpa only [eq, comp_def] using conv
  obtain ⟨F,conv,id⟩ := window_tendsto_of_tent_limits hab u compact target limits
  refine ⟨F,?_ ,id⟩
  have eq : (fun i (x : Icc a b) => flooredInterpolation (M i) (C i) 0 (q i) x) =
      fun i x => u i x := by funext i x; exact (actual i x).symm
  rwa [eq]

#print axioms window_tendsto_of_atom_limits

end KiwiLean.R404
