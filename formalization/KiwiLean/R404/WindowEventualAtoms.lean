import KiwiLean.R404.WindowMeshCover

/-! R404 §5: tent tests need whole mesh cells inside the compact
window only eventually. Empty early cell lists allow direct use of
the affine/histogram comparison without any fake early mesh condition. -/

noncomputable section

open Filter MeasureTheory Set Finset Function
open scoped Topology BoundedContinuousFunction

namespace KiwiLean.R404

def windowIndices (a b M : ℝ) : Finset ℕ :=
  Finset.Ico ⌈M*a⌉₊ ⌊M*b⌋₊

theorem window_tendsto_of_eventual_atom_limits {a b : ℝ} (hab : a < b) (ha : 0 ≤ a)
    (M C : ℕ → ℝ) (q : ℕ → ℕ → ℝ) (hM : ∀ i, 0 < M i)
    (diverges : Tendsto M atTop atTop)
    {A : ℝ} {S : NNReal} (hA : 0 ≤ A)
    (vals : ∀ i k, ⌊M i*a⌋₊ ≤ k → k ≤ ⌊M i*b⌋₊+1 → |scaled (M i) (C i) 0 (q i) k| ≤ A)
    (slopes : ∀ i k, ⌊M i*a⌋₊ ≤ k → k ≤ ⌊M i*b⌋₊ → |scaled (M i) (C i) 1 (q i) k| ≤ (S : ℝ))
    (hMass : ∀ i k, 0 ≤ C i * q i k)
    (target : WindowTent a b → ℝ)
    (atoms : ∀ z, Tendsto (fun i => atomTest (M i) (windowIndices a b (M i))
      (fun k => C i*q i k) (tent z.1.1 z.1.2)) atTop (𝓝 (target z))) :
    ∃ F : Icc a b →ᵇ ℝ,
      TendstoUniformly (fun i (x : Icc a b) => flooredInterpolation (M i) (C i) 0 (q i) x) F atTop ∧
      ∀ z, windowTentIntegral hab.le z F = target z := by
  classical
  obtain ⟨u,actual,compact⟩ := window_profiles_compact ha S 0 M C q hM vals slopes
  have limits (z : WindowTent a b) : Tendsto (windowTentIntegral hab.le z ∘ u) atTop (𝓝 (target z)) := by
    let m (i : ℕ) := ⌈M i*a⌉₊
    let n (i : ℕ) := ⌊M i*b⌋₊
    let ok (i : ℕ) := m i ≤ n i ∧ a ≤ (m i : ℝ)/(M i) ∧ (n i : ℝ)/(M i) ≤ b ∧
      Metric.closedBall z.1.1 z.1.2 ⊆ Icc ((m i : ℝ)/(M i)) ((n i : ℝ)/(M i)) ∧
      ((Finset.Ico (m i) (n i)).card : ℝ) ≤ (b-a)*M i
    have eventual : ∀ᶠ i in atTop, ok i := interior_tent_mesh_cover ha z M hM diverges
    let I (i : ℕ) : Finset ℕ := if ok i then windowIndices a b (M i) else ∅
    have width (i : ℕ) : ((I i).card : ℝ) ≤ (b-a)*M i := by
      by_cases hi : ok i
      · simpa only [I,ite_eq_left hi,windowIndices] using hi.2.2.2.2
      · simpa only [I,ite_eq_right hi,Finset.card_empty,Nat.cast_zero] using
          mul_nonneg (sub_nonneg.mpr hab.le) (hM i).le
    have interval (i k : ℕ) (hk : k ∈ I i) :
        ⌊M i*a⌋₊ ≤ k ∧ k ≤ ⌊M i*b⌋₊ := by
      by_cases hi : ok i
      · simp only [I,ite_eq_left hi,windowIndices,Finset.mem_Ico] at hk
        have hfloor : ⌊M i*a⌋₊ ≤ ⌈M i*a⌉₊ := by
          exact_mod_cast (Nat.floor_le (mul_nonneg (hM i).le ha)).trans (Nat.le_ceil _)
        exact ⟨hfloor.trans hk.1,hk.2.le⟩
      · simp [I,hi] at hk
    have hSlope (i k : ℕ) (hk : k ∈ I i) :
        |scaled (M i) (C i) 1 (q i) k| ≤ (S : ℝ) :=
      slopes i k (interval i k hk).1 (interval i k hk).2
    have mass (i : ℕ) : (∑ k ∈ I i, C i*q i k) ≤ (b-a)*A := by
      calc
        _ ≤ ∑ _k ∈ I i, A/(M i) := by
          apply Finset.sum_le_sum
          intro k hk
          have h := vals i k (interval i k hk).1 ((interval i k hk).2.trans (Nat.le_succ _))
          apply (le_div_iff₀ (hM i)).mpr
          exact (le_abs_self _).trans (by simpa [scaled,diff,mul_comm,mul_left_comm,mul_assoc] using h)
        _ = ((I i).card : ℝ)*(A/(M i)) := by rw [sum_const,nsmul_eq_mul]
        _ ≤ ((b-a)*M i)*(A/(M i)) :=
          mul_le_mul_of_nonneg_right (width i) (div_nonneg hA (hM i).le)
        _ = _ := by field_simp [(hM i).ne']
    have lim : Tendsto (fun i => atomTest (M i) (I i) (fun k => C i*q i k) (tent z.1.1 z.1.2))
        atTop (𝓝 (target z)) := by
      refine (atoms z).congr' ?_
      filter_upwards [eventual] with i hi
      simp only [I,ite_eq_left hi]
    have conv := affine_tent_limit_of_atoms S.coe_nonneg z.2.1 M C I q hM diverges
      width hSlope (fun i k _ => hMass i k) mass lim
    refine conv.congr' ?_
    filter_upwards [eventual] with i hi
    change affineTest (M i) (C i) (I i) (q i) (tent z.1.1 z.1.2) = windowTentIntegral hab.le z (u i)
    simp only [I,ite_eq_left hi,windowIndices]
    exact affineTest_eq_windowTentIntegral hab.le (hM i) hi.1 (q i) z (u i)
      (actual i) hi.2.1 hi.2.2.1 hi.2.2.2.1
  obtain ⟨F,conv,id⟩ := window_tendsto_of_tent_limits hab u compact target limits
  refine ⟨F,?_ ,id⟩
  have eq : (fun i (x : Icc a b) => flooredInterpolation (M i) (C i) 0 (q i) x) =
      fun i x => u i x := by funext i x; exact (actual i x).symm
  rwa [eq]

#print axioms window_tendsto_of_eventual_atom_limits

end KiwiLean.R404

