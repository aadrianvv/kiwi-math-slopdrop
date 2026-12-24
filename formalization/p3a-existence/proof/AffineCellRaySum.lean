import AffineCellFunction

namespace KiwiLean.P3a
open scoped BigOperators Classical
attribute [local instance] optionOrder

noncomputable def IntAffine.base {σ : Type*} (p : IntAffine (Option σ)) : IntAffine σ :=
  ⟨fun i => p.slope (some i),p.intercept⟩

theorem IntAffine.eval_section {σ : Type*} [Fintype σ]
    (p : IntAffine (Option σ)) (x : σ→ℤ) (k : ℤ) :
    p.eval (fun o => o.elim k x) = p.slope none*k+p.base.eval x := by
  simp only [IntAffine.eval,IntAffine.base,Fintype.sum_option,Option.elim_none,Option.elim_some]
  ring

noncomputable def pickCoord {σ : Type*} (i : σ) : IntAffine σ :=
  ⟨fun j => if i=j then 1 else 0,0⟩

@[simp] theorem eval_pickCoord {σ : Type*} [Fintype σ] (i : σ) (x : σ→ℤ) :
    (pickCoord i).eval x=x i := by
  classical
  simp [pickCoord,IntAffine.eval,ite_mul]

noncomputable def augmentedGrid {σ : Type*} [Fintype σ] (r : σ→ℤ) (M : ℤ) :
    Option σ → IntAffine (Option σ)
  | none => pickCoord none
  | some i => ⟨fun o => if o=some i then M else 0,r i⟩

theorem eval_augmentedGrid {σ : Type*} [Fintype σ] (r x : σ→ℤ) (M k : ℤ) :
    (fun o => (augmentedGrid r M o).eval (fun o => o.elim k x)) =
      (fun o => o.elim k (fun i => r i+M*x i)) := by
  funext o
  cases o with
  | none => simp [augmentedGrid]
  | some i => simp [augmentedGrid,IntAffine.eval,ite_mul,add_comm]

theorem affine_piece_bounded_ray_sum {σ : Type*} [Fintype σ]
    (p : AffinePolyPiece (Option σ)) (U : IntAffine σ) (r : σ→ℤ) (M : ℤ)
    (hd : ∀ g∈p.guards,g.slope none≠0 → g.slope none∣M) :
    IsAffineCellFn (fun x => ∑ k∈Finset.Icc 0 (U.eval (fun i => r i+M*x i)),
      p.eval (fun o => o.elim k (fun i => r i+M*x i))) := by
  classical
  let G := {g // g∈p.guards}
  let _ : Fintype G := inferInstanceAs (Fintype {g // g∈p.guards})
  let e := Fintype.equivFin G
  let I := Finset.univ (α := Fin (Fintype.card G))
  let s := fun i => (e.symm i).1.slope none
  let b := fun i => (e.symm i).1.base
  let P := (MvPolynomial.optionEquivLeft ℚ σ) (affinePolyComp p.value (augmentedGrid r M))
  have hs : ∀ i∈I,s i≠0 → s i∣M := fun i _ hh => hd _ (e.symm i).2 hh
  have H (x : σ→ℤ) := affine_rounded_sum_as_cells I s b U r x M hs P
  dsimp only at H
  refine (IsAffineCellFn.sum (lowerCandidates I s ×ˢ upperCandidates I s)
    (fun i => (affineEndpointPiece (lowerCandidates I s) (upperCandidates I s)
       (zeroGridGuards I s b r M) (lowerGridCandidates s b r M)
       (upperGridCandidates s b U r M) P i.1 i.2).eval)
    (fun i _ => IsAffineCellFn.piece _)).congr ?_
  intro x
  rw [H]
  apply Finset.sum_congr rfl
  intro k _
  unfold AffinePolyPiece.eval
  have he : (∀ i∈I,0≤s i*k+(b i).eval (fun j => r j+M*x j)) ↔
      (∀ g∈p.guards,0≤g.eval (fun o => o.elim k (fun j => r j+M*x j))) := by
    constructor
    · intro h g hg
      specialize h (e ⟨g,hg⟩) (Finset.mem_univ _)
      simpa only [s,b,Equiv.symm_apply_apply,IntAffine.eval_section] using h
    · intro h i _
      simpa only [s,b,IntAffine.eval_section] using h _ (e.symm i).2
  by_cases hh : ∀ i∈I,0≤s i*k+(b i).eval (fun j => r j+M*x j)
  · rw [ite_eq_left hh,ite_eq_left (he.mp hh)]
    rw [optionPolynomial_eval_specialize]
    have hc : (fun o : Option σ => o.elim (k:ℚ) (fun j => (x j:ℚ))) =
        (fun o => ((o.elim k x : ℤ):ℚ)) := by funext o; cases o <;> rfl
    rw [hc]
    rw [affinePolyComp_eval]
    congr 1
    congr 1
    funext j
    exact congrArg (fun z : ℤ => (z:ℚ)) (congrFun (eval_augmentedGrid r x M k) j)
  · rw [ite_eq_right hh,ite_eq_right (fun h => hh (he.mpr h))]

#print axioms affine_piece_bounded_ray_sum
end KiwiLean.P3a
