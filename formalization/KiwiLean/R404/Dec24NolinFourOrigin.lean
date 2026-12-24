import KiwiLean.R404.Dec24NolinArmScale
/-! Nolin (2008), (5.5) and (7.13), with the alternating four-letter
word at the punctured origin. An uncolored outer marker is not a
colored endpoint. We allow either convention concerning shared
outer boundary markers, and do not alter the integral radius. -/
noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms
open Set Filter MeasureTheory Clock Function
/-- Each starting edge is one of the six rays in its true counterclockwise
order. Rotating an alternating even word only changes its first color. -/
def fourOriginWord (freeEnds:Bool) (n:ℕ) : Set Config :=
 {ω|∃ (dir:Fin 4→Fin 6) (first:Bool) (V:Fin 4→Set Site) (last out:Fin 4→Site),
  StrictMono dir ∧ Pairwise (Disjoint on V) ∧ (freeEnds=false → Injective out) ∧
  (∀ i z,z∈V i→z≠0 ∧ siteRadius z<n ∧ ω z=parityColor first i) ∧
  (∀ i,Walk (V i) (neighbor (dir i)) (last i) ∧ adjacent (last i) (out i) ∧ siteRadius (out i)=n)}

theorem four_word_to_envelope (free:Bool) (n:ℕ): fourOriginWord free n ⊆ fourEnvelope n := by
  rintro ω ⟨dir,first,V,last,out,ord,ds,_,col,tr⟩
  let A:Threads ω (axialRim n) := ⟨dir,ord,first,V,ds,fun i z hz=>⟨(col i z hz).1,(col i z hz).2.2⟩,
    fun i=>⟨last i,⟨out i,(tr i).2.1,(tr i).2.2⟩,(tr i).1⟩⟩
  refine ⟨A, fun i=>⟨out i,last i,(tr i).2.2,(tr i).2.1,?_⟩⟩
  apply (tr i).1.mono
  intro z hz
  exact ⟨hz,(col i z hz).2.1⟩

theorem envelope_to_free_four (n:ℕ): fourEnvelope n ⊆ fourOriginWord true n := by
  classical
  rintro ω ⟨A,paths⟩
  choose out last lev adj walk using paths
  refine ⟨A.direction,A.first,fun i=>A.region i∩{z|siteRadius z<n},last,out,A.ordered,
    fun i j ne=>(A.disjoint ne).mono inter_subset_left inter_subset_left,fun h=>by contradiction,?_,?_⟩
  · intro i z hz
    exact ⟨(A.colored i z hz.1).1,hz.2,(A.colored i z hz.1).2⟩
  · exact fun i=>⟨walk i,adj i,lev i⟩

theorem free_four_exact (n:ℕ): fourOriginWord true n=fourEnvelope n :=
  Subset.antisymm (four_word_to_envelope true n) (envelope_to_free_four n)

theorem product_word_to_envelope (free:Bool) {p:Set.Icc (0:ℝ) 1}{n:ℕ}{g:ℝ}
    (h:g ≤ |(p:ℝ)-1/2| *(n:ℝ)^2*(siteLaw KiwiLean.R398.Arm.critical).real (fourOriginWord free n)) :
    g ≤ |(p:ℝ)-1/2| *(n:ℝ)^2*axialFour n :=
  h.trans (mul_le_mul_of_nonneg_left (measureReal_mono (four_word_to_envelope free n)) (by positivity))
#print axioms free_four_exact
#print axioms product_word_to_envelope
end KiwiLean.R404.Triangular.OrdinaryArms
