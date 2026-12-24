module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerMixedPairing
public import KiwiLean.SpeyerP2bcSupport.P2bBoxedNormalEuler
public import KiwiLean.SpeyerP2bcSupport.P2bBraidActiveForest

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open scoped Classical BigOperators

variable {n : ℕ} {I : Type*}

noncomputable def RootArrow.realRoot (a : RootArrow (Fin (n+1))) : RealZeroSum n :=
  rootVector a.tail a.head

theorem RootArrow.realRoot_apply (a : RootArrow (Fin (n+1))) (e : Fin (n+1)) :
    a.realRoot.val e = (a.coords e : ℝ) := by
  rw [RootArrow.coords_sub]
  change (Pi.single a.head (1:ℝ) : Fin (n+1) → ℝ) e-(Pi.single a.tail (1:ℝ) : Fin (n+1) → ℝ) e =
    ((basisCoord a.head e-basisCoord a.tail e : ℤ) : ℝ)
  push_cast
  by_cases h : e=a.head <;> by_cases k : e=a.tail <;> simp [basisCoord,h,k,Ne.symm a.distinct,a.distinct]

theorem real_normal_cone_iff_root_coordinates (a : I → RootArrow (Fin (n+1)))
    (J : Finset I) (q : RealZeroSum n) :
    InNormalCone (fun i => dotPair (a i).realRoot) J (dotPair q) ↔
    ∃ c : J → ℝ, (∀ i, 0 ≤ c i) ∧ ∀ e : Fin (n+1),
      q.val e = ∑ i : J, c i * ((a i).coords e : ℝ) := by
  classical
  constructor
  · rintro ⟨c,hc,he⟩
    refine ⟨c,hc,?_⟩
    let y : RealZeroSum n := ∑ i : J, c i • (a i).realRoot
    have H : dotPair q = dotPair y := by
      ext d
      rw [he d]
      simp only [y,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
    have eq := congrArg (fun x : RealZeroSum n => x.val) (dotPair_inj H)
    intro e
    simpa [y,RootArrow.realRoot_apply] using congrFun eq e
  · rintro ⟨c,hc,he⟩
    let y : RealZeroSum n := ∑ i : J, c i • (a i).realRoot
    have H : q = y := by
      apply Subtype.ext
      funext e
      simpa [y,RootArrow.realRoot_apply] using he e
    refine ⟨c,hc,?_⟩
    intro d
    rw [H]
    simp only [y,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]

theorem root_evaluation_surjective_on_zero_sum [DecidableEq I]
    (a : I → RootArrow (Fin (n+1))) (ha : LeafPivot (fun i=>(a i).coords))
    (J : Finset I) :
    Function.Surjective (activeEval (fun i=>dotPair (a i).realRoot) J) := by
  classical
  intro y
  let g (i : I) := if h : i∈J then y ⟨i,h⟩ else 0
  obtain ⟨p,hp⟩ := leaf_pivot_surjective_eval (fun i=>(a i).coords) ha J g
  let o := (∑ e : Fin (n+1),p e)/(n+1)
  have hc : ∑ e : Fin (n+1), (p e-o) = 0 := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    dsimp [o]
    push_cast
    field_simp
    ring
  refine ⟨⟨fun e => p e-o,hc⟩,?_⟩
  funext i
  have H := hp i i.property
  change dotPair (a i).realRoot ⟨fun e=>p e-o,hc⟩ = _
  rw [RootArrow.realRoot,dotPair_root]
  change (p (a i).head-o)-(p (a i).tail-o) = y i
  change (∑ e, ((a i).coords e : ℝ)*p e) = g i at H
  rw [show g i = y i from dite_eq_left i.property,RootArrow.coords_sub] at H
  have B (j : Fin (n+1)) : (∑ e, (basisCoord j e : ℝ)*p e) = p j := by
    rw [Finset.sum_eq_single j]
    · simp [basisCoord]
    · intro e _ he; simp [basisCoord,Pi.single_eq_of_ne he]
    · simp
  simp only [Pi.sub_apply,Int.cast_sub,sub_mul,Finset.sum_sub_distrib,B] at H
  linarith

#print axioms real_normal_cone_iff_root_coordinates
#print axioms root_evaluation_surjective_on_zero_sum
end KiwiLean.Speyer.Structure.Cells
