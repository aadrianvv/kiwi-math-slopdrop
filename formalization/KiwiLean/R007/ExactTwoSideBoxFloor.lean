import KiwiLean.R007.ExactTwoEarlyMarkedLaws
import KiwiLean.R007.ExactShiftedShellPolynomial
import KiwiLean.R007.AllPairedCharge
/-! Genuine finite lower and upper gluing bounds for TWO partition
sizes. A lower price on true low boxes is multiplied by two independent
early rare masses, while the two late lattice atoms are never dropped.
The lower bound may restrict both tolerances to zero without bounding
their positive tails. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal Topology
def replaceTolerances (r s:ℝ)(c:EarlyRecord5):EarlyRecord5:=((r,s),c.2)
theorem finite_tolerance_floor {u v n L:ℕ}(c:EarlyRecord5){r s:ℝ}(hr:r≤c.1.1)(hs:s≤c.1.2):
    late5Event (u:=u) (v:=v) n L (replaceTolerances r s c)⊆late5Event n L c:=by
  intro z hz
  obtain ⟨eq,⟨a,b⟩,d,e⟩:=hz
  exact ⟨eq,⟨a.trans (add_le_add hr le_rfl),b⟩,d.trans (add_le_add hs le_rfl),e⟩

theorem true_two_early_lower (q:Tilt)(n L u v:ℕ)(lp:0<L)(B:Set EarlyWingMark)(bm:MeasurableSet B)
    (pos:∀x∈B,(0:ℝ)≤x.1)(price:ℝ≥0∞)
    (late:∀x∈B,∀y∈B,price≤((tailPairLaw q L u).prod (tailPairLaw q L v))
      (late5Event n L (replaceTolerances 0 0 (pooledEarly (x,y))))):
    price*((earlyLaw q lp) B)^2≤sidePairPrice q (L+u) (L+v) n:=by
  let μ:=earlyLaw q lp;let ν:=μ.prod μ
  have : IsProbabilityMeasure μ:=(Measure.isProbabilityMeasure_map_iff (μ:=pairLaw q L)
    (f:=earlyTriple lp) (measurable_of_countable _).aemeasurable).mpr inferInstance
  let K:=fun w:EarlyWingMark×EarlyWingMark=>((tailPairLaw q L u).prod (tailPairLaw q L v)) (late5Event n L (pooledEarly w))
  change _≤((pairLaw q (L+u)).prod (pairLaw q (L+v))) {z|
    (sizeOfArrays (L+u) z.1=n ∧ sizeOfArrays (L+v) z.2=n) ∧ Dominates (DurfeeCode.mk (L+u) z.1).shape (DurfeeCode.mk (L+v) z.2).shape}
  rw [true_two_early_laws q n L u v lp]
  have C:∀w∈B×ˢB,price≤K w:=by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    exact (late x hx y hy).trans (measure_mono (finite_tolerance_floor _ (pos x hx) (pos y hy)))
  have S:ν (B×ˢB)=(μ B)^2:=by rw [show ν=μ.prod μ from rfl,Measure.prod_prod,pow_two]
  calc price*((earlyLaw q lp) B)^2=∫⁻ _ in B×ˢB,price ∂ν:=by rw [lintegral_const,Measure.restrict_apply_univ,S]
       _≤∫⁻w in B×ˢB,K w ∂ν:=setLIntegral_mono' (bm.prod bm) (fun w hw=>C w hw)
       _≤∫⁻w,K w ∂ν:=setLIntegral_le_lintegral _ _
#print axioms true_two_early_lower
end KiwiLean.R007.BlockFourier.MacroBridge
