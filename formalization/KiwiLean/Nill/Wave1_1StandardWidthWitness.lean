import KiwiLean.Nill.Wave1_1ActualBoundary
import KiwiLean.Nill.Wave1_1FullSpanWitness

open Set Matrix
namespace KiwiLean.Wave1_1

theorem standard_lattice_nondegenerate_matrix {m : ℕ} {J : Type*} [Fintype J] [Nonempty J]
    (v : J → Fin m → ℝ) (hspan : vectorSpan ℝ (convexHull ℝ (range v)) = ⊤) :
    ∃ s, (KiwiLean.Wave1_1MaxSimplex.vertexMatrix (liftHom m ∘ v) s).det ≠ 0 := by
  classical
  let b := EuclideanSpace.basisFun (Fin m) ℝ
  let T := b.toBasis.equivFun
  let u := T.symm ∘ v
  have hRange : T '' range u = range v := by rw [← range_comp]; simp [u,Function.comp_def]
  have hHull : T '' convexHull ℝ (range u) = convexHull ℝ (range v) := by
    exact (T.toLinearMap.image_convexHull _).trans (congrArg (convexHull ℝ) hRange)
  have hU : vectorSpan ℝ (convexHull ℝ (range u)) = ⊤ := by
    apply (Submodule.map_injective_of_injective T.injective)
    have H := AffineMap.map_vectorSpan T.toLinearMap.toAffineMap (s := convexHull ℝ (range u))
    change (vectorSpan ℝ (convexHull ℝ (range u))).map T.toLinearMap = vectorSpan ℝ (T '' convexHull ℝ (range u)) at H
    rw [H,hHull,hspan,Submodule.map_top,LinearEquiv.range]
  obtain ⟨s,hs⟩ := exists_nondegenerate_vertex_matrix b u hU
  let e := finSuccEquiv m
  let M : Matrix (Option (Fin m)) (Option (Fin m)) ℝ :=
    fun i j => i.elim 1 (fun k => b.repr (u (s j)) k)
  refine ⟨s ∘ e,?_⟩
  have hM : reindex e.symm e.symm M =
      KiwiLean.Wave1_1MaxSimplex.vertexMatrix (liftHom m ∘ v) (s ∘ e) := by
    ext i j
    refine Fin.cases ?_ (fun k => ?_) i
    · rfl
    · have H : T (u (s (e j))) = v (s (e j)) := T.apply_symm_apply _
      change b.repr (u (s (e j))) k = v (s (e j)) k
      exact congrFun H k
  rw [← hM,Matrix.det_reindex_self]
  exact hs

#print axioms standard_lattice_nondegenerate_matrix
end KiwiLean.Wave1_1
