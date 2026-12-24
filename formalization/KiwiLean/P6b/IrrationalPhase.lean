import KiwiLean.P6b.AffineRotation
import KiwiLean.P6b.DeletionBranch

/-! P6b §4: the moving density contributes a constant phase shift.
Only differentiability, not a second-order error estimate, is used. -/
namespace KiwiLean.P6b.Deletion
open Filter
open scoped Topology
noncomputable section

/-- Linearization for the exact moving density p+(1-p)/n. -/
theorem shifted_tangent {f : ℝ → ℝ} {d p : ℝ} (hp : p < 1) (hd : HasDerivAt f d p) :
    Tendsto (fun n : ℕ ↦ (n:ℝ)*f (p+(1-p)/n) - (n:ℝ)*f p)
      atTop (𝓝 ((1-p)*d)) := by
  let u (n : ℕ) := (1-p)/(n:ℝ)
  have hpos : 0 < 1-p := sub_pos.mpr hp
  have hu : Tendsto u atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [u,← mul_div_assoc,mul_one,mul_zero] using
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1-p)
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      exact div_pos hpos (Nat.cast_pos.mpr hn)
  refine ((hd.tendsto_slope_zero_right.comp hu).const_mul (1-p)).congr' ?_
  refine Eventually.of_forall ?_
  intro n
  have he : (1-p)*((1-p)/(n:ℝ))⁻¹ = n := by
    rw [inv_div,mul_div_cancel₀ _ hpos.ne']
  change (1-p)*(((1-p)/(n:ℝ))⁻¹ • (f (p+(1-p)/n)-f p)) =
    (n:ℝ)*f (p+(1-p)/n)-(n:ℝ)*f p
  rw [smul_eq_mul,← mul_assoc,he,mul_sub]

theorem shifted_phase {f : ℝ → ℝ} {d p θ : ℝ}
    (hp : p < 1) (hd : HasDerivAt f d p) (hi : Irrational (f p))
    (hθ : 0 ≤ θ) (hθ' : θ < 1) :
    ∃ N : ℕ → ℕ, StrictMono N ∧
      Tendsto (fun j ↦ Int.fract ((N j:ℝ)*f (p+(1-p)/N j))) atTop (𝓝 θ) := by
  obtain ⟨N,hN,_,_,ht,_⟩ := Rotation.phase_subseq
    (x := fun n : ℕ ↦ (n:ℝ)*f (p+(1-p)/n)) hi (shifted_tangent hp hd) hθ hθ'
  exact ⟨N,hN,ht⟩

theorem largeMass_irrational_of_small {t : ℕ} {p : ℝ} (hi : Irrational (smallMass t p)) :
    Irrational (largeMass t p) := by
  have he : Irrational (((1:ℕ):ℝ) - (t:ℝ)*largeMass t p) := by
    simpa only [Nat.cast_one,smallMass] using hi
  exact Irrational.of_natCast_mul t (Irrational.of_natCast_sub 1 he)

/-- Taking each large part of size floor(n*a(pₙ)) gives a phase tending
to zero on a common subsequence for the two extremal constructions. -/
theorem largeMass_phase_zero {t : ℕ} {p : ℝ} (ht : 1 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ)) (hi : Irrational (smallMass t p)) :
    ∃ N : ℕ → ℕ, StrictMono N ∧
      Tendsto (fun j ↦ Int.fract ((N j:ℝ)*largeMass t (p+(1-p)/N j))) atTop (𝓝 0) := by
  have ht' : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have hp := hu.trans_le ((div_le_one ht').mpr (Nat.one_le_cast.mpr ht))
  exact shifted_phase hp (largeMass_strict ht hl).hasDerivAt
    (largeMass_irrational_of_small hi) le_rfl zero_lt_one

theorem smallMass_phase_half {t : ℕ} {p : ℝ} (ht : 1 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ)) (hi : Irrational (smallMass t p)) :
    ∃ N : ℕ → ℕ, StrictMono N ∧
      Tendsto (fun j ↦ Int.fract ((N j:ℝ)*smallMass t (p+(1-p)/N j))) atTop (𝓝 (1/2)) := by
  have ht' : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have hp := hu.trans_le ((div_le_one ht').mpr (Nat.one_le_cast.mpr ht))
  have hd : HasStrictDerivAt (smallMass t) (-((t:ℝ)*(1/(2*(t:ℝ)*massGap t p)))) p :=
    ((largeMass_strict ht hl).const_mul (t:ℝ)).const_sub 1
  exact shifted_phase hp hd.hasDerivAt hi (by norm_num) (by norm_num)

/-- A phase converging to one half forbids an integer only o(1) above
the moving target. This statement remains true on every subsequence. -/
theorem integer_gap_of_phase_half {x : ℕ → ℝ}
    (h : Tendsto (fun j ↦ Int.fract (x j)) atTop (𝓝 (1/2))) :
    ∀ᶠ j in atTop, ∀ k : ℕ, x j ≤ k → (1/4:ℝ) ≤ k - x j := by
  filter_upwards [(tendsto_order.mp h).1 0 (by norm_num),
    (tendsto_order.mp h).2 (3/4) (by norm_num)] with j hl hu
  intro k hk
  change 0 < x j - (⌊x j⌋:ℝ) at hl
  change x j - (⌊x j⌋:ℝ) < 3/4 at hu
  have hf : (⌊x j⌋:ℝ) < k := (sub_pos.mp hl).trans_le hk
  have hki : ⌊x j⌋ < (k:ℤ) := by exact_mod_cast hf
  have hk' : ⌊x j⌋+1 ≤ (k:ℤ) := by omega
  have hc : (⌊x j⌋:ℝ)+1 ≤ k := by exact_mod_cast hk'
  linarith only [hu,hc]

#print axioms largeMass_phase_zero
#print axioms smallMass_phase_half
#print axioms integer_gap_of_phase_half
end
end KiwiLean.P6b.Deletion
