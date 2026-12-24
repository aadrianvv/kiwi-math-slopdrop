import KiwiLean.R398.KSHexColors
import KiwiLean.R398.KSSwitchObservable
import KiwiLean.R404.TriangularFreshTrialProbability

/-! # Exact critical Bernoulli probabilities of finite loop fibres
The verified color-loop equivalence takes the actual critical site law
to normalized cardinality on a loop fibre. The real-measure translation
of the interface-hit probability is exact; only deterministic event
inclusions are needed to bound it by an arm probability. -/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex

open Set MeasureTheory ProbabilityTheory KiwiLean.R404.Triangular
open scoped ENNReal BigOperators Classical
noncomputable section

def boolBit : Bool ≃ ZMod 2 := Equiv.ofBijective
  (fun b => if b then 1 else 0)
  ⟨by
    intro a b eq
    cases a <;> cases b <;> simp at eq ⊢,
   by
    intro y
    rcases HalfGraph.bit_cases y with rfl|rfl
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩⟩

def colorRead {V : Set Site} : (V → Bool) ≃ (V → ZMod 2) :=
  Equiv.arrowCongr (Equiv.refl V) boolBit

theorem critical_read_singleton {V : Set Site} [Finite V] (f : V → Bool) :
    (colorsOnLaw V critical).real {f} = ((1/2:ℝ)^(Nat.card V)) := by
  let : Fintype V := Fintype.ofFinite V
  have b (x : Bool) : (bernoulliMeasure true false critical).real {x}=(1/2:ℝ) := by
    cases x <;> rw [bernoulliMeasure_real_apply critical (measurableSet_singleton _)] <;>
      norm_num [critical,unitInterval.symm,unitInterval.toNNReal] <;> rfl
  rw [measureReal_def,colorsOnLaw,Measure.infinitePi_eq_pi,Measure.pi_singleton,ENNReal.toReal_prod]
  simp only [← measureReal_def,b,Finset.prod_const,Finset.card_univ,Nat.card_eq_fintype_card]

theorem critical_read_ncard {V : Set Site} [Finite V] (T : Set (V → Bool)) :
    (siteLaw critical).real (readColors V ⁻¹' T) = (T.ncard : ℝ) / (Nat.card (V → Bool) : ℝ) := by
  let : Fintype V := Fintype.ofFinite V
  have measurableX : MeasurableSet T := (Set.toFinite T).countable.measurableSet
  rw [(measurePreserving_readColors V critical).measureReal_preimage measurableX.nullMeasurableSet]
  let s := (Set.toFinite T).toFinset
  have eq : (↑s : Set (V → Bool))=T := (Set.toFinite T).coe_toFinset
  have ncard : s.card=T.ncard := (Set.ncard_eq_toFinset_card _).symm
  have card : Nat.card (V → Bool)=2^(Nat.card V) := by
    simp [Nat.card_eq_fintype_card]
  rw [← eq,← sum_measureReal_singleton s]
  simp only [critical_read_singleton,Finset.sum_const,nsmul_eq_mul,ncard,card,Nat.cast_pow,
    Nat.cast_ofNat,div_pow,one_pow,mul_one_div]
  rw [eq]

def loopRead {V : Set Site} [Finite V] {marks : Vertex V → ZMod 2}
    (e : (V → ZMod 2) ≃ LoopFibre (graph V) marks) (ω : Config) : LoopFibre (graph V) marks :=
  e (colorRead (readColors V ω))

theorem critical_loop_ncard {V : Set Site} [Finite V] {marks : Vertex V → ZMod 2}
    (e : (V → ZMod 2) ≃ LoopFibre (graph V) marks) (T : Set (LoopFibre (graph V) marks)) :
    (siteLaw critical).real (loopRead e ⁻¹' T) =
      (T.ncard : ℝ) / (Fintype.card (LoopFibre (graph V) marks) : ℝ) := by
  let : Fintype V := Fintype.ofFinite V
  let c : (V → Bool) ≃ LoopFibre (graph V) marks := colorRead.trans e
  have eq : loopRead e ⁻¹' T = readColors V ⁻¹' (c ⁻¹' T) := rfl
  rw [eq,critical_read_ncard,Set.ncard_preimage_of_injective_subset_range c.injective
    (by intro a _; exact c.surjective a),Nat.card_eq_fintype_card,Fintype.card_congr c]

theorem hitProbability_eq_critical {V : Set Site} [Finite V] {u v : Vertex V}
    (e : (V → ZMod 2) ≃ LoopFibre (graph V) (pairMarks u v)) (A : Set (Vertex V)) :
    twoHitProbability (graph V) u v A = (siteLaw critical).real
      {ω | InterfaceHit (graph V) (loopRead e ω).val u A ∧ InterfaceHit (graph V) (loopRead e ω).val v A} := by
  let T : Set (LoopFibre (graph V) (pairMarks u v)) :=
    {σ | InterfaceHit (graph V) σ.val u A ∧ InterfaceHit (graph V) σ.val v A}
  change _ = (siteLaw critical).real (loopRead e ⁻¹' T)
  rw [critical_loop_ncard]
  have eq : (↑(twoHits (graph V) u v A) : Set (LoopFibre (graph V) (pairMarks u v))) = T := by
    ext x
    simp [T,twoHits]
  rw [← eq,Set.ncard_coe_finset]
  rfl

theorem hitProbability_le_event {V : Set Site} [Finite V] {u v : Vertex V}
    (e : (V → ZMod 2) ≃ LoopFibre (graph V) (pairMarks u v)) {A : Set (Vertex V)} {T : Set Config}
    (incl : ∀ ω, InterfaceHit (graph V) (loopRead e ω).val u A →
      InterfaceHit (graph V) (loopRead e ω).val v A → ω∈T) :
    twoHitProbability (graph V) u v A ≤ (siteLaw critical).real T := by
  rw [hitProbability_eq_critical e]
  exact measureReal_mono (fun ω h => incl ω h.1 h.2)

#print axioms critical_read_ncard
#print axioms critical_loop_ncard
#print axioms hitProbability_le_event

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex
