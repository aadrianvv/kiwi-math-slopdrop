module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerPolarReplay
public import Mathlib.Geometry.Convex.Cone.Basic
public import Mathlib.Data.Finset.Powerset

@[expose] public section

namespace KiwiLean.Speyer.Structure
open scoped BigOperators Classical MonoidAlgebra
variable {I G K V : Type*} [CommGroup G] [Field K] [AddCommGroup V] [Module ℝ V]

def coneRay (C : ConvexCone ℝ V) (u : V) : ConvexCone ℝ V where
  carrier := polarAddRay C u
  smul_mem' := by
    rintro r hr y ⟨t,ht,hy⟩
    refine ⟨r*t,mul_nonneg hr.le ht,?_⟩
    have H := C.smul_mem hr hy
    change r • y - (r*t) • u ∈ C
    simpa only [smul_sub,smul_smul] using H
  add_mem' := by
    rintro x ⟨t,ht,hx⟩ y ⟨s,hs,hy⟩
    refine ⟨t+s,add_nonneg ht hs,?_⟩
    have H := C.add_mem hx hy
    rw [add_smul]
    rwa [show x-t • u+(y-s • u) = x+y-(t • u+s • u) by abel] at H

def generatedCone (S : Set V) : ConvexCone ℝ V := ConvexCone.hull ℝ (insert 0 S)

theorem mem_generated (S : Set V) {u : V} (h : u∈S) : u∈generatedCone S :=
  ConvexCone.subset_hull (R:=ℝ) (Set.mem_insert_of_mem _ h)

theorem zero_mem_generated (S : Set V) : 0∈generatedCone S :=
  ConvexCone.subset_hull (R:=ℝ) (Set.mem_insert _ _)

theorem generated_mono {S T : Set V} (h : S⊆T) : generatedCone S≤generatedCone T :=
  ConvexCone.hull_min (fun x hx => by
    rcases hx with rfl|hx
    · exact zero_mem_generated T
    · exact mem_generated T (h hx))

theorem generated_insert (S : Set V) (u : V) :
    generatedCone (insert u S)=coneRay (generatedCone S) u := by
  apply le_antisymm
  · apply ConvexCone.hull_min
    intro x hx
    rcases hx with hx|hx
    · subst x
      exact ⟨0,le_rfl,by simpa using zero_mem_generated S⟩
    · rcases hx with hx|hx
      · subst x
        exact ⟨1,zero_le_one,by simpa using zero_mem_generated S⟩
      · exact ⟨0,le_rfl,by simpa using mem_generated S hx⟩
  · rintro x ⟨t,ht,hx⟩
    have hX : x-t • u∈generatedCone (insert u S) :=
      generated_mono (Set.subset_insert _ _) hx
    rcases eq_or_lt_of_le ht with h₀|hpos
    · simpa [← h₀] using hX
    · have hU := (generatedCone (insert u S)).smul_mem hpos (mem_generated _ (Set.mem_insert _ _))
      have H := (generatedCone (insert u S)).add_mem hX hU
      simpa only [sub_add_cancel] using H

def signedRays [DecidableEq I] (e : Additive G →+ V) (r : I → G) (A B : Finset I) : Set V :=
  {v | ∃ i ∈ A, v = if i ∈ B then e (Additive.ofMul (r i)) else -(e (Additive.ofMul (r i)))}

theorem powerset_sum_split [DecidableEq I] (A : Finset I) {i : I} (hi : i ∉ A)
    (f : Finset I → K) :
    (∑ B ∈ (insert i A).powerset, f B) =
      (∑ B ∈ A.powerset, f B) + ∑ B ∈ A.powerset, f (insert i B) := by
  rw [Finset.powerset_insert,Finset.sum_union]
  · congr 1
    apply Finset.sum_image
    intro x hx y hy h
    have hnx := Finset.notMem_of_mem_powerset_of_notMem hx hi
    have hny := Finset.notMem_of_mem_powerset_of_notMem hy hi
    simpa [Finset.erase_insert,hnx,hny] using congrArg (fun z : Finset I => z.erase i) h
  · apply Finset.disjoint_left.mpr
    intro B hB hI
    obtain ⟨C,_,rfl⟩ := Finset.mem_image.mp hI
    exact Finset.notMem_of_mem_powerset_of_notMem hB hi (Finset.mem_insert_self _ _)

omit [Module ℝ V] in
theorem signedRays_insert [DecidableEq I] (e : Additive G →+ V) (r : I → G)
    (A B : Finset I) {i : I} (hi : i ∉ A) (hib : i ∉ B) :
    signedRays e r (insert i A) B =
      insert (-(e (Additive.ofMul (r i)))) (signedRays e r A B) ∧
    signedRays e r (insert i A) (insert i B) =
      insert (e (Additive.ofMul (r i))) (signedRays e r A B) := by
  constructor <;> ext x
  · simp only [signedRays, Set.mem_ofPred_eq, Finset.mem_insert, or_and_right,
      exists_or, exists_eq_left, Set.mem_insert_iff, hib, ite_false]
  · have hh (j : I) (hj : j ∈ A) : j ≠ i := fun h => hi (h ▸ hj)
    simp only [signedRays, Set.mem_ofPred_eq, Finset.mem_insert, or_and_right,
      exists_or, exists_eq_left, Set.mem_insert_iff, true_or, ite_true]
    refine or_congr Iff.rfl ?_
    apply exists_congr
    intro j
    by_cases hj : j ∈ A
    · simp [hj,hh j hj]
    · simp [hj]

theorem powerset_polar_cuts [DecidableEq I] (φ : ℚ[G] →+* K) (e : Additive G →+ V)
    (r : I → G) (A : Finset I) (S : Set V)
    (hreg : ∀ i ∈ A, φ (rootDifference (r i)) ≠ 0) (f : Finset I → K)
    (leaf : ∀ B ∈ A.powerset, ∃ w : EvalWitness etaLattice φ
       (polarLattice e (generatedCone (signedRays e r A B ∪ S))), w.value = f B) :
    ∃ w : EvalWitness etaLattice φ (polarLattice e (generatedCone S)),
      w.value = ∑ B ∈ A.powerset, f B := by
  induction A using Finset.induction_on generalizing S f with
  | empty =>
    obtain ⟨w,hw⟩ := leaf ∅ (by simp)
    refine ⟨w.congr ?_,?_⟩
    · have hset : signedRays e r ∅ ∅ ∪ S = S := by
        ext x
        simp [signedRays,Finset.notMem_empty]
      rw [hset]
    · simpa only [Finset.powerset_empty,Finset.sum_singleton,EvalWitness.value_congr] using hw
  | insert i A hi ih =>
    let u := e (Additive.ofMul (r i))
    have hregA : ∀ j ∈ A, φ (rootDifference (r j)) ≠ 0 :=
      fun j hj => hreg j (Finset.mem_insert_of_mem hj)
    have hmem (B) (hb : B ∈ A.powerset) : B ∈ (insert i A).powerset :=
      Finset.mem_powerset.mpr (fun x hx => Finset.mem_insert_of_mem ((Finset.mem_powerset.mp hb) hx))
    have hmem' (B) (hb : B ∈ A.powerset) : insert i B ∈ (insert i A).powerset :=
      Finset.mem_powerset.mpr (Finset.insert_subset_insert i (Finset.mem_powerset.mp hb))
    obtain ⟨N,hN⟩ := ih (insert (-u) S) hregA f (fun B hb => by
      obtain ⟨w,hw⟩ := leaf B (hmem B hb)
      have he : signedRays e r A B ∪ insert (-u) S =
          insert (-u) (signedRays e r A B) ∪ S := by ext x; simp; tauto
      exact ⟨w.congr (by rw [he,(signedRays_insert e r A B hi
          (Finset.notMem_of_mem_powerset_of_notMem hb hi)).1]),
        by simpa only [EvalWitness.value_congr] using hw⟩)
    obtain ⟨P,hP⟩ := ih (insert u S) hregA (fun B => f (insert i B)) (fun B hb => by
      obtain ⟨w,hw⟩ := leaf (insert i B) (hmem' B hb)
      have he : signedRays e r A B ∪ insert u S =
          insert u (signedRays e r A B) ∪ S := by ext x; simp; tauto
      exact ⟨w.congr (by rw [he,(signedRays_insert e r A B hi
          (Finset.notMem_of_mem_powerset_of_notMem hb hi)).2]),
        by simpa only [EvalWitness.value_congr] using hw⟩)
    have hU (x : V) :
        polarLattice e (generatedCone (insert x S)) =
          polarLattice e (polarAddRay (generatedCone S) x) := by
      rw [generated_insert]
      rfl
    obtain ⟨Q,hQ⟩ := polarEval e φ (generatedCone S) (generatedCone S).convex (r i)
        (hreg i (Finset.mem_insert_self _ _)) (P.congr (hU _)) (N.congr (hU _))
    exact ⟨Q,by rw [hQ,EvalWitness.value_congr,EvalWitness.value_congr,hP,hN,
      powerset_sum_split A hi,add_comm]⟩

#print axioms powerset_polar_cuts
end KiwiLean.Speyer.Structure
