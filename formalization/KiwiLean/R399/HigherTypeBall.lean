import KiwiLean.R399.HigherTypeAttachment

/-! R399 §6: the iterated ball estimate for the actual higher-type
refinement hierarchy. The row estimate is at greatest depth; each
ball step moves up one level. -/

open Finset
open scoped Classical

namespace KiwiLean.R399

variable {V : Type*}

theorem higherType_refines_depth {row : V → V → Prop} {A : Finset V}
    {i j : ℕ} (h : i ≤ j) {u v : V}
    (eq : higherType row A j u = higherType row A j v) :
    higherType row A i u = higherType row A i v := by
  induction j, h using Nat.le_induction with
  | base => exact eq
  | succ k _ ih => exact ih (higherType_pred eq)

theorem higher_type_ball_bound [Fintype V] (row : V → V → Prop) (A S : Finset V) (hSA : S ⊆ A)
    (r K : ℕ) (pred : V → V → Bool) [DecidableEq V]
    (byType : ∀ u v x y, openType row S u = openType row S v →
      openType row S x = openType row S y → pred u x = pred v y)
    (budget : ∀ x, ((predictedNeighbors row pred x).image (higherType row A r)).card ≤ K)
    (x : V) :
    ((closedReach (predictedNeighbors row pred) x r).image (openType row A)).card ≤ (K+1)^r := by
  classical
  let N := predictedNeighbors row pred
  have level (j : ℕ) (hj : j ≤ r) (y : V) :
      ((N y).image (higherType row A j)).card ≤ K :=
    (coarsen_card_le (N y) (higherType row A r) (higherType row A j)
      (fun _ _ => higherType_refines_depth hj)).trans (budget y)
  have bound (n : ℕ) (hn : n ≤ r) :
      ((closedReach N x n).image (higherType row A (r-n))).card ≤ (K+1)^n := by
    induction n with
    | zero => simp [closedReach]
    | succ n ih =>
      let j := r-(n+1)
      have hs : r-n = j+1 := by dsimp [j]; omega
      have hinit := ih (by omega)
      rw [hs] at hinit
      let F := higherType row A (j+1)
      let C := higherType row A j
      let U := (closedReach N x n).image F
      have witnesses (f : TypeLabel V (j+1)) :
          ∃ T : Finset (TypeLabel V j), T.card ≤ K+1 ∧
            ∀ z, F z = f → ∀ y ∈ insert z (N z), C y ∈ T := by
        by_cases e : ∃ z, F z = f
        · obtain ⟨z,hz⟩ := e
          refine ⟨insert (C z) ((N z).image C),
            (card_insert_le _ _).trans (Nat.add_le_add_right (level j (by dsimp [j]; omega) z) 1),?_⟩
          intro v hv y hy
          have eq : F v = F z := hv.trans hz.symm
          rcases mem_insert.mp hy with hy|hy
          · exact mem_insert.mpr (Or.inl (hy ▸ higherType_pred eq))
          · have b : ∀ u v x y, C u = C v → C x = C y → pred u x = pred v y := by
              intro u v s t hu hs
              exact byType u v s t
                (openType_refines hSA (higherType_refines_depth (Nat.zero_le j) hu))
                (openType_refines hSA (higherType_refines_depth (Nat.zero_le j) hs))
            obtain ⟨w,hw,hC⟩ := higherType_attachment row A j pred b eq ⟨y,hy,rfl⟩
            exact mem_insert_of_mem (mem_image.mpr ⟨w,hw,hC⟩)
        · exact ⟨∅,by simp,fun z hz _ _ => False.elim (e ⟨z,hz⟩)⟩
      choose T hsize hcover using witnesses
      have sub : (closedReach N x (n+1)).image C ⊆ U.biUnion T := by
        intro c hc
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hc
        obtain ⟨z,hz,hy'⟩ := mem_biUnion.mp hy
        exact mem_biUnion.mpr ⟨F z,mem_image.mpr ⟨z,hz,rfl⟩,hcover _ z rfl y hy'⟩
      change ((closedReach N x (n+1)).image C).card ≤ (K+1)^(n+1)
      rw [pow_succ]
      exact ((card_le_card sub).trans
        (card_biUnion_le_card_mul U T (K+1) (fun f _ => hsize f))).trans
        (Nat.mul_le_mul_right _ hinit)
  let B (j : ℕ) : Prop := ((closedReach N x r).image (higherType row A j)).card ≤ (K+1)^r
  have h : B (r-r) := bound r le_rfl
  have h0 := (congrArg B (Nat.sub_self r)).mp h
  dsimp only [B,N,higherType] at h0
  convert h0 using 1
  congr 2
  exact Subsingleton.elim _ _

#print axioms higher_type_ball_bound

end KiwiLean.R399
