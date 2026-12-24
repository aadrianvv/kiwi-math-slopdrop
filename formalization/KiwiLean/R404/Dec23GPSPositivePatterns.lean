import KiwiLean.R404.Dec23GPSFinitePatterns

/-! No alternating-sign network events need be inferred separately:
convergence of every *positive intersection* of finitely many literal
quad crossings suffices for all their pattern probabilities. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace KiwiLean.R404.GPSCutoff
variable {X Q ι : Type*} [MeasurableSpace X]

def mask (read : Q → X → Bool) (A B : Finset Q) : Set X :=
  {x | (∀ q ∈ A, read q x = true) ∧ (∀ q ∈ B, read q x = false)}

theorem positive_to_patterns (l : Filter ι) (p : ι → ProbabilityMeasure X) (read : Q → X → Bool)
    (mr : ∀ q, Measurable (read q))
    (h : ∀ A : Finset Q, ∃ t : ℝ, Tendsto (fun n => (p n:Measure X).real
      {x | ∀ q ∈ A, read q x = true}) l (𝓝 t)) : PatternLimits l p read := by
  classical
  have P (B : Finset Q) : ∀ A : Finset Q, ∃ t : ℝ,
      Tendsto (fun n => (p n:Measure X).real (mask read A B)) l (𝓝 t) := by
    induction B using Finset.induction_on with
    | empty => intro A; simpa only [mask,Finset.notMem_empty,IsEmpty.forall_iff,implies_true,forall_const,and_true] using h A
    | @insert q B _ ih =>
      intro A
      obtain ⟨t,tlim⟩ := ih A
      obtain ⟨u,ulim⟩ := ih (insert q A)
      have cut : MeasurableSet {x | read q x = true} := (mr q) (measurableSet_singleton true)
      have minus : mask read A (insert q B) = mask read A B \ {x | read q x = true} := by
        ext x
        cases hq : read q x <;> simp [mask,hq]
      have plus : mask read (insert q A) B = mask read A B ∩ {x | read q x = true} := by
        ext x
        simp only [mask,mem_ofPred,Finset.forall_mem_insert,mem_inter_iff]
        tauto
      refine ⟨t-u,(tlim.sub ulim).congr (fun n => ?_)⟩
      rw [plus,minus]
      have E := measureReal_sdiff_add_inter (μ:=(p n:Measure X)) (s:=mask read A B) cut
      linarith
  intro S b
  let A := S.filter (fun q => ∃ hq : q ∈ S, b ⟨q,hq⟩ = true)
  let B := S.filter (fun q => ∃ hq : q ∈ S, b ⟨q,hq⟩ = false)
  obtain ⟨t,lim⟩ := P B A
  have E : {x | readCode read S x = b} = mask read A B := by
    ext x
    constructor
    · intro e
      refine ⟨?_,?_⟩ <;> intro q hq <;> obtain ⟨hq0,hq',hv⟩ := Finset.mem_filter.mp hq <;>
        exact (congrFun e ⟨q,hq0⟩).trans hv
    · rintro ⟨a,c⟩
      funext q
      cases hq : b q with
      | false => exact c q.val (Finset.mem_filter.mpr ⟨q.property,q.property,hq⟩)
      | true => exact a q.val (Finset.mem_filter.mpr ⟨q.property,q.property,hq⟩)
  simpa only [E] using (show ∃ t, Tendsto (fun n => (p n:Measure X).real (mask read A B)) l (𝓝 t) from ⟨t,lim⟩)
#print axioms positive_to_patterns
end KiwiLean.R404.GPSCutoff
