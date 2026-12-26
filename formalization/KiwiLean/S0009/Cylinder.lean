import KiwiLean.S0009.Matches
import KiwiLean.S0009.Simple
import KiwiLean.S0009.FairLaw

/-! The exact finite-word law for every deterministic restart of
a simple symmetric walk. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory ProbabilityTheory
open scoped Topology
open scoped ENNReal

def cylinder (m : ℕ) (w : Word) : Set Path := {p | Matches w (shift p m)}
def letters (w : Word) (i : ℕ) : Set ℤ := {step (if h : i < w.length then w[i] else false)}

lemma cylinder_eq (m : ℕ) (w : Word) :
    cylinder m w = ⋂ i ∈ Finset.range w.length, coordinate (m+i) ⁻¹' letters w i := by
  ext p
  simp only [cylinder,mem_ofPred_eq,Matches,mem_iInter,Finset.mem_range,mem_preimage,
    letters,mem_singleton_iff,coordinate,shift]
  exact forall_congr' fun i => forall_congr' fun h => by rw [dite_eq_left h]

lemma cylinder_meas (m : ℕ) (w : Word) : MeasurableSet (cylinder m w) := by
  rw [cylinder_eq]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    (Set.to_countable _).measurableSet.preimage (coordinate_meas _)

namespace Simple
variable {μ : Measure Path} [IsProbabilityMeasure μ] (S : Simple μ)
include S

lemma letter (i : ℕ) (b : Bool) :
    μ (coordinate i ⁻¹' {KiwiLean.S0009.step b}) = ENNReal.ofReal (1/2) := by
  rw [←ofReal_measureReal (measure_ne_top μ _)]
  congr 1
  cases b
  · have H : coordinate i ⁻¹' {KiwiLean.S0009.step false} =ᵐ[μ] {p | p i = 1}ᶜ := by
      filter_upwards [S.step i] with p hp
      rcases hp with q|q <;> simp [coordinate,KiwiLean.S0009.step,q]
    rw [measureReal_congr H,probReal_compl_eq_one_sub
      (measurableSet_eq_fun (measurable_pi_apply i) measurable_const),S.fair]
    norm_num
  exact S.fair i

lemma cylinder_price (m : ℕ) (w : Word) :
    μ (cylinder m w) = ENNReal.ofReal (fairCoin.ticket w) := by
  have H := S.independent.precomp (show Function.Injective (fun i => m+i) from
    fun _ _ e => Nat.add_left_cancel e)
  have D := H.measure_inter_preimage_eq_mul (Finset.range w.length) (sets := letters w)
    (fun _ _ => (Set.to_countable _).measurableSet)
  rw [cylinder_eq,D,fair_ticket,ENNReal.ofReal_pow (by norm_num)]
  simp only [letters,S.letter,Finset.prod_const,Finset.card_range]

lemma cylinders_price (m : ℕ) {W : Set Word} {n : ℕ} (h : W ⊆ duration n) :
    μ (⋃ w : W, cylinder m w) = fairCoin.law W := by
  have D : Pairwise (Function.onFun Disjoint (fun w : W => cylinder m w)) := by
    intro w v ne
    apply Set.disjoint_left.mpr
    intro p hw hv
    exact ne (Subtype.ext (Matches.unique hw hv
      ((show w.val.length = n from h w.property).trans (show v.val.length = n from h v.property).symm)))
  rw [measure_iUnion D (fun _ => cylinder_meas _ _),fairCoin.full]
  exact tsum_congr fun w => S.cylinder_price _ _

lemma has_word (m n : ℕ) : ∀ᵐ p ∂μ, ∃ w ∈ duration n, Matches w (shift p m) := by
  have E := S.cylinders_price m (Subset.rfl : duration n ⊆ duration n)
  rw [fair_duration] at E
  have G : ∀ᵐ p ∂μ, p ∈ ⋃ w : duration n, cylinder m w := by
    apply ae_iff.mpr
    rw [show {p | p ∉ ⋃ w : duration n, cylinder m w} = (⋃ w : duration n, cylinder m w)ᶜ by rfl,
      prob_compl_eq_one_sub (MeasurableSet.iUnion (fun _ => cylinder_meas _ _)),E,tsub_self]
  filter_upwards [G] with p hp
  obtain ⟨w,hw⟩ := mem_iUnion.mp hp
  exact ⟨w,w.property,hw⟩

end Simple
end KiwiLean.S0009
