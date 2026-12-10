module

public import KiwiLean.SpeyerP2aSupport.SpeyerActualOrderGrouping

@[expose] public section

open Set Matroid Polynomial
open scoped BigOperators
namespace KiwiLean.Speyer

/-- Raw quadratic fixed-point term; by design it evaluates the actual
ordered prefix ranks, not independently supplied root lists. -/
noncomputable def localQuadratic {E : Type*} {n : ℕ} (M : Matroid E)
    (L : List E) (x : Fin (n+1) → ℝ) (d : ℕ) : ℝ :=
  quadraticNumerator (fun i => rankJump M L i.val) x (Fin.last n) d /
    adjacentDenom (List.ofFn x)

noncomputable def localLowerQuadratic {E : Type*} {n : ℕ} (M : Matroid E)
    (L : List E) (x : Fin (n+1) → ℝ) (d : ℕ) : ℝ :=
  lowerQuadraticNumerator (fun i => rankJump M L i.val) x (Fin.last n) d /
    adjacentDenom (List.ofFn x)

noncomputable def localMixed {E : Type*} {n : ℕ} (D K : Matroid E)
    (L : List E) (x : Fin (n+1) → ℝ) (d : ℕ) : ℝ :=
  quotientProduct (fun i => rankJump K L i.val) x *
    (basisFactor (fun i => rankJump D L i.val) x).coeff d /
      adjacentDenom (List.ofFn x)

theorem local_quadratic_difference_of_length {E : Type*} (M : Matroid E) {e : E}
    (L : List E) (n : ℕ) (hL : L.length = n+1) (hnd : L.Nodup)
    (he : M.IsNonloop e) (hC : M.coloops = ∅)
    (hDC : (M ＼ {e}).coloops = ∅) (hground : {x | x ∈ L} = M.E \ {e})
    (x : Fin (n+1) → ℝ) (w : ℝ) (d : ℕ)
    (hx : (List.ofFn x).Nodup) (hw : w ∉ List.ofFn x) :
    (∑ k : Fin (n+2), localQuadratic M (L.insertIdx k.val e)
      (@Fin.insertNth (n+1) (fun _ => ℝ) k w x) d) -
      localQuadratic (M ＼ {e}) L x d - localLowerQuadratic (M ／ {e}) L x d =
      localMixed (M ＼ {e}) (M ／ {e}) L x d := by
  have H (l : ℕ) (hl : 0 < l) (hL' : L.length = l)
      (x' : Fin l → ℝ) (hx' : (List.ofFn x').Nodup) (hw' : w ∉ List.ofFn x') :
      (∑ k : Fin (l+1),
        quadraticNumerator (fun (i : Fin (l+1)) => rankJump M (L.insertIdx k.val e) i.val)
          (@Fin.insertNth l (fun _ => ℝ) k w x') (Fin.last l) d /
          adjacentDenom ((List.ofFn x').insertIdx k.val w)) -
      quadraticNumerator (fun i => rankJump (M ＼ {e}) L i.val) x' ⟨l-1,by omega⟩ d /
        adjacentDenom (List.ofFn x') -
      lowerQuadraticNumerator (fun i => rankJump (M ／ {e}) L i.val) x' ⟨l-1,by omega⟩ d /
        adjacentDenom (List.ofFn x') =
      quotientProduct (fun i => rankJump (M ／ {e}) L i.val) x' *
        (basisFactor (fun i => rankJump (M ＼ {e}) L i.val) x').coeff d /
          adjacentDenom (List.ofFn x') := by
    subst l
    exact actual_quadratic_order_difference M L hl hnd he hC hDC hground x' w d hx' hw'
  have H' := H (n+1) (by omega) hL x hx hw
  have hq : (⟨n+1-1,by omega⟩ : Fin (n+1)) = Fin.last n := Fin.ext (by simp)
  simpa only [localQuadratic, localLowerQuadratic, localMixed,ofFn_insertNth,hq] using H'

theorem old_traversal_range {E : Type*} {n : ℕ} (f : Fin (n+2) → E)
    (hf : Function.Injective f) (s : FixedOrder (n+1)) :
    Set.range (fun i : Fin (n+1) => f (s i).succ) = Set.range f \ {f 0} := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,rfl⟩,fun h => Fin.succ_ne_zero _ (hf h)⟩
  · rintro ⟨⟨j,rfl⟩,hj⟩
    have H : j ≠ 0 := fun h => hj (by simp [h])
    exact ⟨s.symm (j.pred H),by simp [Fin.succ_pred]⟩

theorem nodup_ofFn_of_injective {E : Type*} {n : ℕ} (f : Fin n → E)
    (hf : Function.Injective f) : (List.ofFn f).Nodup := by
  rw [List.nodup_iff_injective_get]
  intro i j h
  apply Fin.ext
  have H : f ⟨i.val,by simpa using i.isLt⟩ = f ⟨j.val,by simpa using j.isLt⟩ := by
    simpa [List.getElem_ofFn] using h
  exact congrArg (fun k : Fin n => k.val) (hf H)

/-- Global quadratic difference for three raw diagonal localization
sums, with the mixed term expressed entirely on the old ground. -/
theorem actual_global_quadratic_difference {E : Type*} (M : Matroid E) {e : E}
    (n : ℕ) (f : Fin (n+2) → E) (hf : Function.Injective f)
    (hF : Set.range f = M.E) (h0 : f 0 = e)
    (he : M.IsNonloop e) (hC : M.coloops = ∅) (hDC : (M ＼ {e}).coloops = ∅)
    (z : Fin (n+2) → ℝ) (hz : Function.Injective z) (d : ℕ) :
    let old (s : FixedOrder (n+1)) := List.ofFn (fun i => f (s i).succ)
    let x (s : FixedOrder (n+1)) (i : Fin (n+1)) := z (s i).succ
    (∑ s : FixedOrder (n+2), localQuadratic M
      (List.ofFn (fun i => f (s i))) (fun i => z (s i)) d) -
      (∑ s : FixedOrder (n+1), localQuadratic (M ＼ {e}) (old s) (x s) d) -
      (∑ s : FixedOrder (n+1), localLowerQuadratic (M ／ {e}) (old s) (x s) d) =
      (∑ s : FixedOrder (n+1), localMixed (M ＼ {e}) (M ／ {e}) (old s) (x s) d) := by
  dsimp only
  rw [sum_ordersByMark,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s _
  let L := List.ofFn (fun i => f (s i).succ)
  let x (i : Fin (n+1)) := z (s i).succ
  have hL : L.length = n+1 := List.length_ofFn
  have hnd : L.Nodup := nodup_ofFn_of_injective _
    (hf.comp (Fin.succ_injective _ |>.comp s.injective))
  have hR : {y | y ∈ L} = M.E \ {e} := by
    change {y | y ∈ List.ofFn (fun i => f (s i).succ)} = _
    have H : {y | y ∈ List.ofFn (fun i => f (s i).succ)} =
        Set.range (fun i => f (s i).succ) := by ext y; exact List.mem_ofFn
    rw [H, old_traversal_range f hf s, hF,h0]
  have hx : (List.ofFn x).Nodup := nodup_ofFn_of_injective _
    (hz.comp (Fin.succ_injective _ |>.comp s.injective))
  have hw : z 0 ∉ List.ofFn x := by
    intro H
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp H
    exact Fin.succ_ne_zero (s i) (hz hi)
  simp_rw [ordersByMark_insertion,ofFn_insertNth,h0]
  exact local_quadratic_difference_of_length M L n hL hnd he hC hDC hR x (z 0) d hx hw

#print axioms actual_global_quadratic_difference
end KiwiLean.Speyer
