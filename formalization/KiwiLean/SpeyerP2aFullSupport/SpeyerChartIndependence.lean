module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerGroundChart

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Set Matroid Polynomial
open scoped BigOperators Polynomial Classical

theorem hOrderPoly_comap_reorder {E : Type*} {n : ℕ} (M : Matroid E) (f : Fin (n+2) → E)
    (T : Fin (n+2) → ℝ) (p s : FinOrder (n+2)) :
    hOrderPoly (M.comap (f ∘ p)) (T ∘ p) s = hOrderPoly (M.comap f) T (p*s) := by
  unfold hOrderPoly
  have E : MvPolynomial.eval (T ∘ p) (pathDen s) = MvPolynomial.eval T (pathDen (p*s)) := by
    rw [pathDen,pathDen,map_prod,map_prod]
    simp only [map_sub,MvPolynomial.eval_X,Function.comp_apply, Equiv.Perm.mul_apply]
  rw [E]
  congr 1
  apply Finset.prod_congr rfl
  intro k _
  simp only [Function.comp_apply, Equiv.Perm.mul_apply,chart_jump]
  rfl

theorem classicalH_comap_reorder {E : Type*} {n : ℕ} (M : Matroid E) (f : Fin (n+2) → E)
    (T : Fin (n+2) → ℝ) (p : FinOrder (n+2)) :
    classicalHPoly (M.comap (f ∘ p)) (T ∘ p) = classicalHPoly (M.comap f) T := by
  unfold classicalHPoly
  simp_rw [hOrderPoly_comap_reorder]
  exact Equiv.sum_comp (Equiv.mulLeft p) (hOrderPoly (M.comap f) T)

theorem same_ground_reorder {E : Type*} {n : ℕ} (f g : Fin n → E)
    (hf : Function.Injective f) (hg : Function.Injective g) (H : Set.range f = Set.range g) :
    ∃ p : FinOrder n, g = f ∘ p := by
  let c : Set.range g ≃ Set.range f := {
    toFun := fun y => ⟨y.val,H.symm ▸ y.property⟩
    invFun := fun y => ⟨y.val,H ▸ y.property⟩
    left_inv := fun _ => Subtype.ext rfl
    right_inv := fun _ => Subtype.ext rfl }
  let e := (Equiv.ofInjective g hg).trans (c.trans (Equiv.ofInjective f hf).symm)
  refine ⟨e,?_⟩
  funext i
  exact (congrArg Subtype.val ((Equiv.ofInjective f hf).apply_symm_apply (c ((Equiv.ofInjective g hg) i)))).symm

set_option maxHeartbeats 350000 in
theorem classicalH_chart_independent {E : Type*} {n : ℕ} (M : Matroid E)
    (f g : Fin (n+2) → E) (hf : Function.Injective f) (hg : Function.Injective g)
    (hF : Set.range f = M.E) (hG : Set.range g = M.E)
    (hN : ∀ i∈M.E, M.IsNonloop i) (hC : ∀ i∈M.E, ¬M.IsColoop i)
    (T U : Fin (n+2) → ℝˣ) (hT : Function.Injective T) (hU : Function.Injective U) :
    classicalHPoly (M.comap g) (fun i => (U i : ℝ)) = classicalHPoly (M.comap f) (fun i => (T i : ℝ)) := by
  obtain ⟨p,hp⟩ := same_ground_reorder f g hf hg (hF.trans hG.symm)
  have he (i : Fin (n+2)) : g i∈M.E := hG ▸ Set.mem_range_self i
  have hn' (i : Fin (n+2)) : (M.comap g).IsNonloop i :=
    (chart_nonloop M g i).mpr (hN (g i) (he i))
  have hc' (i : Fin (n+2)) : ¬(M.comap g).IsColoop i :=
    (chart_coloop M g hg hG i).not.mpr (hC (g i) (he i))
  calc
    _ = classicalHPoly (M.comap g) (fun i => (T (p i) : ℝ)) :=
      classicalHPoly_independent (M.comap g) (chart_ground M g hG) hn' hc' U (T ∘ p) hU
        (hT.comp p.injective)
    _ = classicalHPoly (M.comap (f ∘ p)) (fun i => (T (p i) : ℝ)) :=
      congrArg (fun a : Fin (n+2) → E => classicalHPoly (M.comap a) (fun i => (T (p i) : ℝ))) hp
    _ = _ := classicalH_comap_reorder M f (fun i => (T i : ℝ)) p

#print axioms classicalH_chart_independent
end KiwiLean.Speyer.Structure
