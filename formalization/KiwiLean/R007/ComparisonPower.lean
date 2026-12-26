import KiwiLean.R007.CarrierPrice
import KiwiLean.R007.GraphicalPower
import KiwiLean.R007.PairComparison
import KiwiLean.R007.CrossedWingsCount

/-! # A polynomial lower bound for two independent uniform partitions

The mass of the selected buffered carriers is Ω(n^(-1/4)). Central
Durfee sides use O(n^(1/4)) bins and terminal charges use O(n^(1/4))
more. Matching in both coordinates squares the mass at a cost of
O(√n), giving an unconditional Ω(1/n) lower bound.
-/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch
open MeasureTheory ProbabilityTheory Filter Real SideCLT BlockFourier YoungDiagram
open scoped ENNReal

local instance orderSpace (n : ℕ) : MeasurableSpace (Nat.Partition n) := ⊤
local instance orderDiscrete (n : ℕ) : DiscreteMeasurableSpace (Nat.Partition n) :=
  inferInstanceAs (@DiscreteMeasurableSpace (Nat.Partition n) ⊤)

theorem ordered_fraction (n : ℕ) :
    (orderedProbability n).toReal = (Nat.card (Ordered n):ℝ) / partCount n ^ 2 := by
  classical
  let U := uniformOn (Set.univ : Set (Nat.Partition n))
  let s := {p : Nat.Partition n × Nat.Partition n |
    Dominates (ofPartition p.1) (ofPartition p.2)}
  have hs := s.toFinite
  let c := (Fintype.card (Nat.Partition n):ℝ≥0∞)⁻¹
  have he (z : Nat.Partition n × Nat.Partition n) : U.prod U {z} = c*c := by
    rcases z with ⟨p,q⟩
    rw [← Set.singleton_prod_singleton,Measure.prod_prod]
    simp [U,c,uniformOn_univ]
  have hw := finite_constant_atoms (U.prod U) (c*c) hs.toFinset (fun z _ => he z)
  have hc : Nat.card s = Nat.card (Ordered n) := Nat.card_congr (toOrdered n)
  have hc' : hs.toFinset.card = Nat.card (Ordered n) := by
    rw [← hc,Nat.card_coe_set_eq,s.ncard_eq_toFinset_card hs]
  rw [hs.coe_toFinset,hc'] at hw
  change (U.prod U s).toReal = _
  rw [hw,ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_mul]
  simp [c,partCount,Nat.card_eq_fintype_card,div_eq_mul_inv,pow_two]

theorem ordered_le_comparable (n : ℕ) :
    (orderedProbability n).toReal ≤ (comparableProbability n).toReal := by
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  exact measure_mono (fun _ hz => Or.inl hz)

theorem ordered_power :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c ≤ (n:ℝ) * (orderedProbability n).toReal := by
  obtain ⟨C,hC,hf⟩ := partition_price
  obtain ⟨c,hc,hg⟩ := central_mass
  let K := sqrt (2 + 6*energyFactor C/c)
  have hd := energyFactor_nonneg hC
  have hk : 0 < K := by unfold K; positivity
  have hk' : K^2 = 2 + 6*energyFactor C/c := Real.sq_sqrt (by positivity)
  let A := C * exp (4 * sqrt (continuumArea b))
  let D := A^2 * ((2*K/c)^2 * slotCost K)
  have hp : 0 < A := by unfold A; positivity
  have hs : 0 < slotCost K := by unfold slotCost; positivity
  have hd' : 0 < D := by unfold D; positivity
  refine ⟨1/D,by positivity,?_⟩
  obtain ⟨M,hM⟩ := eventually_atTop.1 (hf.and hg)
  filter_upwards [eventually_ge_atTop (2*M),eventually_ge_atTop 16] with n hn hn'
  let m := n-2*n.sqrt
  have hr : n ≤ 2*m := by
    have hu : 4 ≤ n.sqrt := Nat.le_sqrt'.mpr hn'
    have hb := (Nat.mul_le_mul_right _ hu).trans (Nat.sqrt_le n)
    unfold m
    omega
  have hm : 0 < m := by omega
  obtain ⟨hf',hg'⟩ := hM m (by omega)
  have h1 : partCount n ≤ A * partCount m := root_price hC hf' hm hr (by unfold m; omega)
  have h2 := ordered_carrier_count hc hC hk hk' hm
    (show m+2*n.sqrt=n by unfold m; omega)
    (Nat.mul_le_mul_left 2 (Nat.sqrt_le_sqrt (show m ≤ n by unfold m; omega))) hf' hg'
  rw [ordered_fraction,← mul_div_assoc,div_le_div_iff₀ hd' (sq_pos_of_pos (partCount_pos n)),one_mul]
  apply (pow_le_pow_left₀ (partCount_pos n).le h1 2).trans
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left h2 (sq_nonneg A)).trans_eq (by unfold D; ring)

end KiwiLean.R007.Switch

namespace KiwiLean.R007
open Filter

theorem comparison_power_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c ≤ (n:ℝ) * (orderedProbability n).toReal ∧
      c ≤ (n:ℝ) * (comparableProbability n).toReal := by
  obtain ⟨c,hc,h⟩ := Switch.ordered_power
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with n hn
  exact ⟨hn,hn.trans (mul_le_mul_of_nonneg_left (Switch.ordered_le_comparable n)
    (Nat.cast_nonneg _))⟩

#print axioms comparison_power_lower
#print axioms graphical_quarter_lower
end KiwiLean.R007
