import PeriodicAffineRayFold

namespace KiwiLean.P3a
open scoped BigOperators Classical

theorem affine_ray_fold_preserves_periodic_cells {σ : Type*} [Fintype σ]
    (u : σ→ℤ) (i₀ : σ) (f : (σ→ℤ)→ℚ)
    (hf : IsPeriodicAffineCellFn f) : IsPeriodicAffineCellFn (rayFold u i₀ f) := by
  classical
  obtain ⟨m,hm,hf⟩ := hf
  choose L hL using hf
  let addr (a : ResGrid σ m) (t : Fin m) (i : σ) := resVal a i-(t.val:ℤ)*u i
  let phasePieces : ResGrid σ m × Fin m → List (AffinePolyPiece (Option σ)) :=
    fun z => (L (residueOf m hm (addr z.1 z.2))).map (fun p =>
      p.comp (rayPhaseCoord u (fun i => addr z.1 z.2 i/(m:ℤ))))
  obtain ⟨D,hD,hdiv⟩ := ray_work_modulus phasePieces
  refine ⟨m*D,Nat.mul_pos hm hD,?_⟩
  intro R
  let a := residueOf m hm (resVal R)
  let d := fun i => resVal R i/(m:ℤ)
  let y (x : σ→ℤ) := fun i => d i+(D:ℤ)*x i
  let U (t : Fin m) := rayPhaseUpper i₀ ((resVal a i₀-(t.val:ℤ))/(m:ℤ))
  have hy (x : σ→ℤ) : (fun i => resVal R i+((m*D:ℕ):ℤ)*x i) =
      fun i => resVal a i+(m:ℤ)*y x i := by
    funext i
    change resVal R i+((m*D:ℕ):ℤ)*x i = resVal (residueOf m hm (resVal R)) i+
      (m:ℤ)*(resVal R i/(m:ℤ)+(D:ℤ)*x i)
    rw [residueOf_eq,Nat.cast_mul]
    have H := Int.emod_add_mul_ediv (resVal R i) (m:ℤ)
    linear_combination -H
  let F (t : Fin m) (x : σ→ℤ) :=
    ∑ k∈Finset.Icc 0 ((U t).eval (y x)),
      ((phasePieces (a,t)).map (fun p => p.eval (fun o => o.elim k (y x)))).sum
  have H (t : Fin m) : IsAffineCellFn (F t) := by
    have H' := IsAffineCellFn.of_list (phasePieces (a,t))
      (fun p x => ∑ k∈Finset.Icc 0 ((U t).eval (y x)),p.eval (fun o => o.elim k (y x)))
      (fun p hp => affine_piece_bounded_ray_sum p (U t) d (D:ℤ) (hdiv (a,t) p hp))
    apply H'.congr
    intro x
    let B := Finset.Icc 0 ((U t).eval (y x))
    change ((phasePieces (a,t)).map (fun p => ∑ k∈B,p.eval (fun o => o.elim k (y x)))).sum =
      ∑ k∈B,((phasePieces (a,t)).map (fun p => p.eval (fun o => o.elim k (y x)))).sum
    let K := phasePieces (a,t)
    change (K.map _).sum = ∑ k∈B,(K.map _).sum
    clear H' F
    induction K with
    | nil => simp
    | cons p K ih => simp only [List.map_cons,List.sum_cons,Finset.sum_add_distrib,ih]
  apply (IsAffineCellFn.sum Finset.univ F (fun t _ => H t)).congr
  intro x
  rw [hy,rayFold,ray_full_phase_sum m hm (resVal a i₀) (y x i₀)]
  apply Finset.sum_congr rfl
  intro t _
  unfold F
  simp only [U,eval_rayPhaseUpper]
  apply Finset.sum_congr rfl
  intro k _
  have address := residue_phase_address m hm (resVal a) (y x) u t k
  dsimp only at address
  rw [address]
  unfold phasePieces
  simp only [List.map_map,Function.comp_def,AffinePolyPiece.eval_comp,eval_rayPhaseCoord]
  exact (hL (residueOf m hm (addr a t)) (fun i => y x i-k*u i+addr a t i/(m:ℤ))).symm

#print axioms affine_ray_fold_preserves_periodic_cells
end KiwiLean.P3a
