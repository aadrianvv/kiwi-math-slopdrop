import KiwiLean.R007.AllAreaCap
import KiwiLean.R007.NormalizedEndpoints

/-! # A comparison for ordinary partition numbers on the square-root scale

The Boltzmann normalizer cancels at any fixed tilt. The area atom cap
controls arbitrary targets, while the central mass has its exact positive
local asymptotic. In particular no asymptotic formula for p(n) is needed.
-/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.SideCLT
open MeasureTheory ProbabilityTheory Filter Real KiwiLean.R007.BlockFourier
open scoped ENNReal Topology

def partCount (n : ℕ) : ℝ := Nat.card (Nat.Partition n)
theorem partCount_pos (n : ℕ) : 0 < partCount n := by
  unfold partCount
  exact_mod_cast (Nat.card_pos (α:=Nat.Partition n))

theorem area_count (q : Tilt) (m : ℕ) :
    (boltzLaw q).real (atArea m) = partCount m * ((normalizer q)⁻¹ * (q:ℝ)^m) := by
  classical
  have H := finite_atArea m
  have hs : H.toFinset.card = Nat.card (Nat.Partition m) := by
    rw [Nat.card_congr (codesAtSize m),Nat.card_coe_set_eq,Set.ncard_eq_toFinset_card _ H]
  have he := finite_constant_atoms (boltzLaw q)
      ((ENNReal.ofReal (normalizer q))⁻¹ * ENNReal.ofReal ((q:ℝ)^m)) H.toFinset
      (fun u hu => by rw [boltz_singleton,show u.area=m from H.mem_toFinset.mp hu])
  rw [H.coe_toFinset,hs] at he
  rw [measureReal_def,he,ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_mul,
    ENNReal.toReal_inv,ENNReal.toReal_ofReal (KiwiLean.R007.normalizer_pos _).le,
    ENNReal.toReal_ofReal (pow_pos q.property.1 _).le]
  rfl

theorem partition_price : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
    partCount k ≤ C * partCount n * exp (((k:ℝ)-n) / temperature n) := by
  obtain ⟨B,hB,h⟩ := all_area_cap
  let c := normalizerPrice/2
  have cp : 0 < c := half_pos normalizer_pos
  refine ⟨B/c,div_pos hB cp, ?_⟩
  filter_upwards [h, original_exact_size_price.eventually
    (lt_mem_nhds (half_lt_self normalizer_pos))] with n hn hm
  intro k
  have hu := hn k
  have e : originalScale n * (boltzLaw (originalTilt n)).real (atArea k) ≤
      B/c * (originalScale n * (boltzLaw (originalTilt n)).real (atArea n)) := by
    apply hu.trans
    exact (le_of_eq (div_mul_cancel₀ B cp.ne').symm).trans
      (mul_le_mul_of_nonneg_left hm.le (div_pos hB cp).le)
  rw [area_count,area_count] at e
  have q (m : ℕ) : (originalTilt n:ℝ)^m = exp (-(m:ℝ)/temperature n) :=
    expTilt_pow _ (temperature_pos n) _
  rw [q,q] at e
  let P := originalScale n * (normalizer (originalTilt n))⁻¹
  have hp : 0 < P := mul_pos (scale_pos_of_integer _) (inv_pos.mpr (KiwiLean.R007.normalizer_pos _))
  apply le_of_mul_le_mul_left _ (mul_pos hp (exp_pos (-(k:ℝ)/temperature n)))
  rw [mul_mul_mul_comm P _ (B/c * partCount n),← exp_add,
    show -(k:ℝ)/temperature n + ((k:ℝ)-n)/temperature n = -(n:ℝ)/temperature n by ring]
  unfold P
  convert e using 1 <;> ring

#print axioms partition_price
end KiwiLean.R007.SideCLT
