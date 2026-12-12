module

public import KiwiLean.SpeyerP2bcSupport.P2bBraidNormalBridge
public import KiwiLean.SpeyerP2bcSupport.P2bChamberPairClearing

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open scoped Classical BigOperators

variable {n : ℕ} {I : Type*} [DecidableEq I]

theorem RootArrow.sum_coords (a : RootArrow (Fin (n+1))) :
    ∑ e, a.coords e = 0 := by
  rw [RootArrow.coords_sub]
  simp [basisCoord,Finset.sum_sub_distrib]

noncomputable def rootConeAddSubmonoid [Fintype I] (a : I → RootArrow (Fin (n+1))) :
    AddSubmonoid (Fin (n+1) → ℤ) where
  carrier := { q | ∃ c : I→ℝ, (∀ i, 0≤c i) ∧
    ∀ e, (∑ i, c i*((a i).coords e : ℝ)) = q e}
  zero_mem' := ⟨0,fun _=>le_rfl,by simp⟩
  add_mem' := by
    rintro q r ⟨c,hc,he⟩ ⟨d,hd,hf⟩
    refine ⟨c+d,fun i=>add_nonneg (hc i) (hd i),?_⟩
    intro e
    simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib,he,hf,Int.cast_add]

theorem rootCone_contains_arrow [Fintype I] (a : I → RootArrow (Fin (n+1))) (i : I) :
    (a i).coords ∈ rootConeAddSubmonoid a := by
  refine ⟨Pi.single i (1:ℝ),?_ ,?_⟩
  · intro j; by_cases eq : j=i
    · subst j; simp
    · simp [Pi.single_eq_of_ne eq]
  · intro e
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · simp

omit [DecidableEq I] in
theorem rootCone_coordinate_sum [Fintype I] (a : I → RootArrow (Fin (n+1)))
    (q : Fin (n+1) → ℤ) (hq : q ∈ rootConeAddSubmonoid a) : ∑ e, q e = 0 := by
  obtain ⟨c,_,he⟩ := hq
  have H (i : I) : ∑ e, ((a i).coords e : ℝ) = 0 := by
    exact_mod_cast (a i).sum_coords
  have W : ∑ e, (q e : ℝ) = 0 := by
    simp only [← he]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,H,mul_zero,Finset.sum_const_zero]
  exact_mod_cast W

noncomputable def castZeroSumRoot (q : Fin (n+1) → ℤ) (hq : ∑ e, q e = 0) : RealZeroSum n :=
  ⟨fun e => (q e : ℝ),by change (∑ e, (q e : ℝ)) = 0; exact_mod_cast hq⟩

omit [DecidableEq I] in
theorem rootCone_iff_normal [Fintype I] (a : I → RootArrow (Fin (n+1)))
    (J : Finset I) (q : Fin (n+1) → ℤ) (hq : ∑ e, q e=0) :
    q ∈ rootConeAddSubmonoid (fun i : J => a i) ↔
      InNormalCone (fun i => dotPair (a i).realRoot) J (dotPair (castZeroSumRoot q hq)) := by
  rw [real_normal_cone_iff_root_coordinates]
  constructor
  · rintro ⟨c,hc,h⟩
    exact ⟨c,hc,fun e=>(h e).symm⟩
  · rintro ⟨c,hc,h⟩
    exact ⟨c,hc,fun e=>(h e).symm⟩

omit [DecidableEq I] in
theorem rootCone_univ [Fintype I] (a : I → RootArrow (Fin (n+1))) :
    rootConeAddSubmonoid (fun i : (Finset.univ : Finset I) => a i) = rootConeAddSubmonoid a := by
  classical
  ext q
  let e : (Finset.univ : Finset I) ≃ I :=
    ⟨Subtype.val,fun i=>⟨i,Finset.mem_univ _⟩,fun _=>rfl,fun _=>rfl⟩
  constructor
  · rintro ⟨c,hc,h⟩
    refine ⟨c ∘ e.symm,fun i=>hc _,?_⟩
    intro j
    rw [← h j]
    exact Equiv.sum_comp e.symm (fun i : (Finset.univ : Finset I) => c i * ((a i).coords j : ℝ))
  · rintro ⟨c,hc,h⟩
    refine ⟨c ∘ e,fun i=>hc _,?_⟩
    intro j
    rw [← h j]
    exact Equiv.sum_comp e (fun i : I => c i * ((a i).coords j : ℝ))

theorem boxed_root_cone_euler [Fintype I] {X : Type*} [Fintype X]
    (a : I → RootArrow (Fin (n+1))) (b : I → ℝ)
    (full : ∀ d : RealZeroSum n, (∀ i, dotPair (a i).realRoot d = 0) → d=0)
    (nonempty : ∃ z, HalfspaceFeasible (fun i=>dotPair (a i).realRoot) b z)
    (leaf : ∀ z, HalfspaceFeasible (fun i=>dotPair (a i).realRoot) b z →
      LeafPivot (fun i : activeConstraints (fun i=>dotPair (a i).realRoot) b z => (a i).coords))
    (p : X → RealZeroSum n) (w : X → ℤ)
    (hp : ∀ x, HalfspaceFeasible (fun i=>dotPair (a i).realRoot) b (p x))
    (mass : ∀ J : Finset I, (∃ z, HalfspaceFeasible (fun i=>dotPair (a i).realRoot) b z ∧
      J ⊆ activeConstraints (fun i=>dotPair (a i).realRoot) b z) →
      (∑ x, if J ⊆ activeConstraints (fun i=>dotPair (a i).realRoot) b (p x) then w x else 0)=1) :
    (∑ x, w x • latticeIndicator
      (↑(rootConeAddSubmonoid
        (fun i : activeConstraints (fun i=>dotPair (a i).realRoot) b (p x) => a i)) :
          Set (Fin (n+1) → ℤ))) =
      latticeIndicator (↑(rootConeAddSubmonoid a) : Set (Fin (n+1) → ℤ)) := by
  funext q
  simp only [Finset.sum_apply,Pi.smul_apply,latticeIndicator]
  simp only [smul_eq_mul]
  have F : (∑ x, w x * (if q ∈ rootConeAddSubmonoid
      (fun i : activeConstraints (fun i=>dotPair (a i).realRoot) b (p x) => a i) then 1 else 0)) =
    ∑ x, if q ∈ rootConeAddSubmonoid
      (fun i : activeConstraints (fun i=>dotPair (a i).realRoot) b (p x) => a i) then w x else 0 := by
    apply Finset.sum_congr rfl
    intro x _
    split <;> simp
  change (∑ x, w x * (if q ∈ rootConeAddSubmonoid
      (fun i : activeConstraints (fun i=>dotPair (a i).realRoot) b (p x) => a i) then 1 else 0)) =
    if q ∈ rootConeAddSubmonoid a then 1 else 0
  rw [F]
  by_cases hq : ∑ e, q e=0
  · have surj (z : RealZeroSum n) (hz : HalfspaceFeasible (fun i=>dotPair (a i).realRoot) b z) :
        Function.Surjective (activeEval (fun i=>dotPair (a i).realRoot)
          (activeConstraints (fun i=>dotPair (a i).realRoot) b z)) := by
      let J := activeConstraints (fun i=>dotPair (a i).realRoot) b z
      intro c
      let a' (i : J) := a i
      obtain ⟨d,hd⟩ := root_evaluation_surjective_on_zero_sum a' (leaf z hz) Finset.univ
        (fun i => c i.val)
      refine ⟨d,?_⟩
      funext i
      exact congrFun hd ⟨i,Finset.mem_univ _⟩
    have H := boxed_normal_euler (fun i=>dotPair (a i).realRoot) b full nonempty surj p w hp mass
      (dotPair (castZeroSumRoot q hq))
    simpa only [← rootCone_iff_normal a _ q hq,rootCone_univ a] using H
  · rw [ite_eq_right (fun k => hq (rootCone_coordinate_sum a q k))]
    apply Finset.sum_eq_zero
    intro x _
    exact ite_eq_right (fun k => hq (rootCone_coordinate_sum _ q k))

#print axioms boxed_root_cone_euler
end KiwiLean.Speyer.Structure.Cells
