import AffineRoundedSum

namespace KiwiLean.P3a
open scoped BigOperators Classical

/-- Finite sum of guarded rational polynomials on integral coordinates. -/
def IsAffineCellFn {σ : Type*} [Fintype σ] (f : (σ→ℤ)→ℚ) : Prop :=
  ∃ L : List (AffinePolyPiece σ),∀ x,f x=(L.map (fun p => p.eval x)).sum

theorem IsAffineCellFn.zero {σ : Type*} [Fintype σ] :
    IsAffineCellFn (fun _ : σ→ℤ => 0) := ⟨[],fun _ => rfl⟩

theorem IsAffineCellFn.piece {σ : Type*} [Fintype σ] (p : AffinePolyPiece σ) :
    IsAffineCellFn p.eval := ⟨[p], by simp⟩

theorem IsAffineCellFn.congr {σ : Type*} [Fintype σ] {f g : (σ→ℤ)→ℚ}
    (hf : IsAffineCellFn f) (h : ∀ x,f x=g x) : IsAffineCellFn g :=
  (funext h) ▸ hf

theorem IsAffineCellFn.add {σ : Type*} [Fintype σ] {f g : (σ→ℤ)→ℚ}
    (hf : IsAffineCellFn f) (hg : IsAffineCellFn g) :
    IsAffineCellFn (fun x => f x+g x) := by
  obtain ⟨L,hL⟩ := hf
  obtain ⟨K,hK⟩ := hg
  exact ⟨L++K,by simp [hL,hK]⟩

theorem IsAffineCellFn.sum {σ ι : Type*} [Fintype σ] (I : Finset ι)
    (F : ι→(σ→ℤ)→ℚ) (h : ∀ i∈I,IsAffineCellFn (F i)) :
    IsAffineCellFn (fun x => ∑ i∈I,F i x) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (IsAffineCellFn.zero (σ:=σ))
  | insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    apply (h i (Finset.mem_insert_self _ _)).add
    exact ih (fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem IsAffineCellFn.of_list {σ ι : Type*} [Fintype σ] (L : List ι)
    (F : ι→(σ→ℤ)→ℚ) (h : ∀ i∈L,IsAffineCellFn (F i)) :
    IsAffineCellFn (fun x => (L.map (fun i => F i x)).sum) := by
  induction L with
  | nil => exact IsAffineCellFn.zero
  | cons i L ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (h i (by simp)).add (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))

noncomputable def AffinePolyPiece.comp {σ τ : Type*} [Fintype σ] [Fintype τ]
    (p : AffinePolyPiece σ) (q : σ→IntAffine τ) : AffinePolyPiece τ :=
  ⟨p.guards.image (fun g => g.comp q),affinePolyComp p.value q⟩

theorem AffinePolyPiece.eval_comp {σ τ : Type*} [Fintype σ] [Fintype τ]
    (p : AffinePolyPiece σ) (q : σ→IntAffine τ) (x : τ→ℤ) :
    (p.comp q).eval x = p.eval (fun i => (q i).eval x) := by
  classical
  unfold AffinePolyPiece.eval
  have he : (∀ g∈p.guards.image (fun g => g.comp q),0≤g.eval x) ↔
      ∀ g∈p.guards,0≤g.eval (fun i => (q i).eval x) := by
    simp only [Finset.forall_mem_image,IntAffine.eval_comp]
  simp only [AffinePolyPiece.comp,affinePolyComp_eval,he]

theorem IsAffineCellFn.comp {σ τ : Type*} [Fintype σ] [Fintype τ]
    {f : (σ→ℤ)→ℚ} (hf : IsAffineCellFn f) (q : σ→IntAffine τ) :
    IsAffineCellFn (fun x => f (fun i => (q i).eval x)) := by
  obtain ⟨L,hL⟩ := hf
  exact ⟨L.map (fun p => p.comp q), by simp [hL,List.map_map,Function.comp_def,AffinePolyPiece.eval_comp]⟩

#print axioms IsAffineCellFn.comp
end KiwiLean.P3a
