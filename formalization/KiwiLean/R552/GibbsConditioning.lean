import KiwiLean.R552.FreeProbability

/-! # Exact conditional laws under forced vacancies

Deleted vertices are retained as isolated vertices. Keeping the type
fixed makes all finite matching sets literal subsets of one another.
-/

set_option autoImplicit false

open Set Finset
open scoped BigOperators Classical
noncomputable section
namespace KiwiLean.R552

variable {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)

omit [DecidableEq V] [Fintype V] in
def avoidVertices (A : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ u ∉ A ∧ v ∉ A
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

omit [DecidableEq V] [Fintype V] in
@[simp] theorem avoidVertices_empty : avoidVertices G ∅ = G := by
  ext u v
  simp [avoidVertices]

omit [Fintype V] in
@[simp] theorem avoidVertices_union (A B : Finset V) :
    avoidVertices (avoidVertices G A) B = avoidVertices G (A∪B) := by
  ext u v
  simp only [avoidVertices,Finset.mem_union,not_or]
  tauto

omit [DecidableEq V] [Fintype V] in
theorem avoidVertices_le (A : Finset V) : avoidVertices G A ≤ G :=
  fun _ _ h => h.1

theorem isMatching_avoidVertices (A : Finset V) (M : Finset (Sym2 V)) :
    IsMatching (avoidVertices G A) M ↔ IsMatching G M ∧ A ⊆ free M := by
  constructor
  · intro hm
    refine ⟨?_,?_⟩
    · exact ⟨fun e he => SimpleGraph.edgeSet_mono (avoidVertices_le G A) (hm.1 e he),hm.2⟩
    · intro u hu
      apply mem_free.mpr
      intro e he hUE
      obtain ⟨v,rfl⟩ := Sym2.mem_iff_exists.mp hUE
      exact (hm.1 _ he).2.1 hu
  · intro ⟨hm,hA⟩
    refine ⟨?_,hm.2⟩
    intro e he
    induction e using Sym2.ind with
    | h u v =>
      have h := hm.1 _ he
      exact ⟨h,fun hu => mem_free.mp (hA hu) _ he (Sym2.mem_iff.mpr (Or.inl rfl)),
        fun hv => mem_free.mp (hA hv) _ he (Sym2.mem_iff.mpr (Or.inr rfl))⟩

private def sizedAvoidEquiv (A : Finset V) (t : ℕ) :
    SizedMatching (avoidVertices G A) t ≃ {M : SizedMatching G t // A ⊆ free M.1} where
  toFun M := ⟨⟨M.1,((isMatching_avoidVertices G A M.1).mp M.2.1).1,M.2.2⟩,
    ((isMatching_avoidVertices G A M.1).mp M.2.1).2⟩
  invFun M := ⟨M.1.1,(isMatching_avoidVertices G A M.1.1).mpr ⟨M.1.2.1,M.2⟩,M.1.2.2⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private theorem tested_sum_avoid (A : Finset V) (t : ℕ) (f : Finset (Sym2 V) → ℝ) :
    (∑ M : SizedMatching G t, freeTest A M.1*f M.1) =
      ∑ M : SizedMatching (avoidVertices G A) t, f M.1 := by
  calc
    _ = ∑ M : SizedMatching G t, (if A ⊆ free M.1 then f M.1 else 0) := by
      exact Finset.sum_congr rfl fun M _ => by simp [freeTest,ite_mul]
    _ = ∑ M : {M : SizedMatching G t // A ⊆ free M.1}, f M.1.1 := by
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype (p := fun M : SizedMatching G t => A ⊆ free M.1)
        (Finset.univ.filter _) (fun _ => by simp) _
    _ = _ := (Fintype.sum_equiv (sizedAvoidEquiv G A t) _ _ (fun _ => rfl)).symm

theorem freeProbability_eq_partition_ratio (x : ℝ) (A : Finset V) :
    freeProbability G x A = matchValue (avoidVertices G A) x / matchValue G x := by
  unfold freeProbability gibbsMean
  rw [matchValue_sum (avoidVertices G A) x]
  apply congrArg (· / matchValue G x)
  refine Finset.sum_congr rfl fun t _ => congrArg (x^t * ·) ?_
  have h := tested_sum_avoid G A t (fun _ => 1)
  simpa only [mul_one,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,matchingCount_eq_card] using h

/-- Conditional on all vertices in A being free, the law is the exact
Gibbs law of the graph with A deleted. -/
theorem gibbsMean_condition_free {x : ℝ} (hx : 0 ≤ x) (A : Finset V)
    (f : Finset (Sym2 V) → ℝ) :
    gibbsMean G x (fun M => freeTest A M*f M) =
      freeProbability G x A * gibbsMean (avoidVertices G A) x f := by
  rw [freeProbability_eq_partition_ratio]
  unfold gibbsMean
  simp only [tested_sum_avoid]
  have hG := (matchValue_pos G hx).ne'
  have hA := (matchValue_pos (avoidVertices G A) hx).ne'
  field_simp [hG,hA]

@[simp] theorem freeTest_singleton (u : V) (M : Finset (Sym2 V)) :
    freeTest {u} M = if u ∈ free M then 1 else 0 := by simp [freeTest]

@[simp] theorem freeTest_insert (u : V) (A : Finset V) (M : Finset (Sym2 V)) :
    freeTest (insert u A) M = freeTest {u} M * freeTest A M := by
  by_cases hu : u ∈ free M <;> by_cases hA : A ⊆ free M <;> simp [freeTest,Finset.insert_subset_iff,hu,hA]

theorem freeProbability_insert_exact {x : ℝ} (hx : 0 ≤ x) (A : Finset V) (u : V) :
    freeProbability G x (insert u A) =
      freeProbability G x A * freeProbability (avoidVertices G A) x {u} := by
  unfold freeProbability
  calc
    _ = gibbsMean G x (fun M => freeTest A M*freeTest {u} M) := by
      exact gibbsMean_congr G x fun M => (freeTest_insert u A M.1).trans (mul_comm _ _)
    _ = _ := gibbsMean_condition_free G hx A (freeTest {u})

variable [DecidableRel G.Adj]

private theorem tested_vertex_partition (M : Matching G) (u : V) (f : Finset (Sym2 V) → ℝ) :
    f M.1 = freeTest {u} M.1*f M.1 +
      ∑ v ∈ G.neighborFinset u, (if s(u,v) ∈ M.1 then f M.1 else 0) := by
  by_cases hu : u ∈ free M.1
  · have hno (v : V) : s(u,v) ∉ M.1 :=
      fun h => mem_free.mp hu _ h (Sym2.mem_iff.mpr (Or.inl rfl))
    simp only [freeTest_singleton,hu,ite_true,one_mul,hno,ite_false,Finset.sum_const_zero,add_zero]
  · have hcv : u ∈ covered M.1 := by simpa [free] using hu
    obtain ⟨e,he,huE⟩ := mem_covered.mp hcv
    obtain ⟨v,rfl⟩ := Sym2.mem_iff_exists.mp huE
    have hv : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr (M.2.1 _ he)
    have hsum : ∑ w ∈ G.neighborFinset u, (if s(u,w) ∈ M.1 then f M.1 else 0) = f M.1 := calc
      _ = (if s(u,v) ∈ M.1 then f M.1 else 0) := by
        apply Finset.sum_eq_single v
        · intro w _ hvw
          have hno : s(u,w) ∉ M.1 := by
            intro hw
            have hh := M.2.eq_of_incident hw he (v := u)
              (Sym2.mem_iff.mpr (Or.inl rfl)) (Sym2.mem_iff.mpr (Or.inl rfl))
            rcases Sym2.eq_iff.mp hh with hh | hh
            · exact hvw hh.2
            · exact hvw (hh.2.trans hh.1)
          simp [hno]
        · exact fun h => (h hv).elim
      _ = _ := by simp [he]
    rw [hsum]
    simp only [freeTest_singleton,hu,ite_false,zero_mul,zero_add]

/-- Disintegrate over the unique edge incident to u, or the absence of one. -/
theorem gibbsMean_vertex_split {x : ℝ} (hx : 0 ≤ x)
    (u : V) (f : Finset (Sym2 V) → ℝ) :
    gibbsMean G x f =
      freeProbability G x {u} * gibbsMean (avoidVertices G {u}) x f +
      ∑ v ∈ G.neighborFinset u, (x * freeProbability G x {u,v}) *
        gibbsMean (avoidVertices G {u,v}) x (fun M => f (insert s(u,v) M)) := by
  rw [← gibbsMean_condition_free G hx {u}]
  have h := gibbsMean_congr G x (f := f) (g := fun M => freeTest {u} M*f M +
    ∑ v ∈ G.neighborFinset u, if s(u,v) ∈ M then f M else 0)
    (fun M => tested_vertex_partition G M u f)
  rw [gibbsMean_add,gibbsMean_sum] at h
  rw [h]
  congr 1
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [gibbsMean_insert G ((G.mem_neighborFinset _ _).mp hv)]
  have he : (fun M : Finset (Sym2 V) => if u ∈ free M ∧ v ∈ free M then f (insert s(u,v) M) else 0) =
      (fun M => freeTest {u,v} M * f (insert s(u,v) M)) := by
    funext M
    by_cases hU : u ∈ free M <;> by_cases hV : v ∈ free M <;>
      simp only [freeTest_insert,freeTest_singleton,hU,hV,ite_true,ite_false,true_and,false_and,
        and_false,one_mul,zero_mul,mul_zero]
  rw [he,gibbsMean_condition_free G hx {u,v},mul_assoc]

theorem freeProbability_vertex_split {x : ℝ} (hx : 0 ≤ x) (u : V) :
    1 = freeProbability G x {u} + ∑ v ∈ G.neighborFinset u, x * freeProbability G x {u,v} := by
  simpa only [gibbsMean_one _ hx,mul_one] using gibbsMean_vertex_split G hx u (fun _ => 1)

theorem freeProbability_reciprocal {x : ℝ} (hx : 0 ≤ x) (u : V) :
    1 = freeProbability G x {u} *
      (1+x * ∑ v ∈ G.neighborFinset u, freeProbability (avoidVertices G {u}) x {v}) := by
  conv_lhs => rw [freeProbability_vertex_split G hx u]
  rw [mul_add,mul_one,Finset.mul_sum,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  have h : ({u,v} : Finset V) = insert v {u} := by ext w; simp [or_comm]
  rw [h,freeProbability_insert_exact G hx]
  ring

#print axioms gibbsMean_vertex_split
#print axioms freeProbability_reciprocal

end KiwiLean.R552
