module

public import KiwiLean.SpeyerP2bcSupport.P2cActualCubicDifference

@[expose] public section
namespace KiwiLean.Speyer
open Polynomial Set Matroid
open scoped Classical BigOperators Polynomial

noncomputable def localCubic {E : Type*} {n : ℕ} (M : Matroid E)
    (L : List E) (x : Fin (n+1) → ℝ) (d : ℕ) : ℝ :=
  cubicNumerator (fun i => rankJump M L i.val) x (Fin.last n) d /
    adjacentDenom (List.ofFn x)

noncomputable def localLowerCubic {E : Type*} {n : ℕ} (M : Matroid E)
    (L : List E) (x : Fin (n+1) → ℝ) (d : ℕ) : ℝ :=
  lowerCubicNumerator (fun i => rankJump M L i.val) x (Fin.last n) d /
    adjacentDenom (List.ofFn x)

noncomputable def localMixedCubic {E : Type*} {n : ℕ} (D K : Matroid E)
    (L : List E) (x : Fin (n+1) → ℝ) (d : ℕ) : ℝ :=
  quotientProduct (fun i => rankJump K L i.val) x *
    (basisFactor (fun i => rankJump D L i.val) x).coeff d *
    (filteredRoots (fun i => rankJump D L i.val) x (Fin.last n)).coeff 1 /
      adjacentDenom (List.ofFn x)

theorem local_cubic_difference_of_length {E : Type*} (M : Matroid E) {e : E}
    (L : List E) (n : ℕ) (hL : L.length = n+1) (hnd : L.Nodup)
    (he : M.IsNonloop e) (hC : M.coloops = ∅)
    (hDC : (M ＼ {e}).coloops = ∅) (hground : {x | x ∈ L} = M.E \ {e})
    (x : Fin (n+1) → ℝ) (w : ℝ) (d : ℕ)
    (hx : (List.ofFn x).Nodup) (hw : w ∉ List.ofFn x) :
    (∑ k : Fin (n+2), localCubic M (L.insertIdx k.val e)
      (@Fin.insertNth (n+1) (fun _ => ℝ) k w x) d) -
      localCubic (M ＼ {e}) L x d - localLowerCubic (M ／ {e}) L x d =
      localMixedCubic (M ＼ {e}) (M ／ {e}) L x d := by
  have H (l : ℕ) (hl : 0 < l) (hL' : L.length = l)
      (x' : Fin l → ℝ) (hx' : (List.ofFn x').Nodup) (hw' : w ∉ List.ofFn x') :
      (∑ k : Fin (l+1),
        cubicNumerator (fun (i : Fin (l+1)) => rankJump M (L.insertIdx k.val e) i.val)
          (@Fin.insertNth l (fun _ => ℝ) k w x') (Fin.last l) d /
          adjacentDenom ((List.ofFn x').insertIdx k.val w)) -
      cubicNumerator (fun i => rankJump (M ＼ {e}) L i.val) x' ⟨l-1,by omega⟩ d /
        adjacentDenom (List.ofFn x') -
      lowerCubicNumerator (fun i => rankJump (M ／ {e}) L i.val) x' ⟨l-1,by omega⟩ d /
        adjacentDenom (List.ofFn x') =
      quotientProduct (fun i => rankJump (M ／ {e}) L i.val) x' *
        (basisFactor (fun i => rankJump (M ＼ {e}) L i.val) x').coeff d *
        (filteredRoots (fun i => rankJump (M ＼ {e}) L i.val) x' ⟨l-1,by omega⟩).coeff 1 /
          adjacentDenom (List.ofFn x') := by
    subst l
    exact actual_cubic_order_difference M L hl hnd he hC hDC hground x' w d hx' hw'
  have H' := H (n+1) (by omega) hL x hx hw
  have hq : (⟨n+1-1,by omega⟩ : Fin (n+1)) = Fin.last n := Fin.ext (by simp)
  simpa only [localCubic, localLowerCubic, localMixedCubic,ofFn_insertNth,hq] using H'

/-- Global cubic difference for three raw diagonal localization
sums, with the mixed term expressed entirely on the old ground. -/
theorem actual_global_cubic_difference {E : Type*} (M : Matroid E) {e : E}
    (n : ℕ) (f : Fin (n+2) → E) (hf : Function.Injective f)
    (hF : Set.range f = M.E) (h0 : f 0 = e)
    (he : M.IsNonloop e) (hC : M.coloops = ∅) (hDC : (M ＼ {e}).coloops = ∅)
    (z : Fin (n+2) → ℝ) (hz : Function.Injective z) (d : ℕ) :
    let old (s : FixedOrder (n+1)) := List.ofFn (fun i => f (s i).succ)
    let x (s : FixedOrder (n+1)) (i : Fin (n+1)) := z (s i).succ
    (∑ s : FixedOrder (n+2), localCubic M
      (List.ofFn (fun i => f (s i))) (fun i => z (s i)) d) -
      (∑ s : FixedOrder (n+1), localCubic (M ＼ {e}) (old s) (x s) d) -
      (∑ s : FixedOrder (n+1), localLowerCubic (M ／ {e}) (old s) (x s) d) =
      (∑ s : FixedOrder (n+1), localMixedCubic (M ＼ {e}) (M ／ {e}) (old s) (x s) d) := by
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
  exact local_cubic_difference_of_length M L n hL hnd he hC hDC hR x (z 0) d hx hw

#print axioms actual_global_cubic_difference
end KiwiLean.Speyer
