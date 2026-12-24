import KiwiLean.P25a.CellPalette
import KiwiLean.R418.OwnPersistentPatch

/-! R407 §8. Every sufficiently large finite set contains arbitrarily
many prescribed terms of a single rational indiscernible sequence in
the original domain. No elementary extension is used. -/

namespace KiwiLean.P25a
open Finset KiwiLean.R418 KiwiLean.R418.CanonicalLayers
set_option autoImplicit false

variable {α : Type*} {G : GroupOn α}

def ContainsRow (G : GroupOn α) (W : Finset α) (k : ℕ) :=
  ∃ I : ℚ ↪ α, OrbitIndiscernibleOn G I Set.univ ∅ ∧
    ∃ e : Fin k ↪o ℚ, ∀ i, I (e i) ∈ W

theorem shift_ind {ι : Type*} [LinearOrder ι] {I : ι → α}
    (ind : OrbitIndiscernibleOn G I Set.univ ∅) (g : G) :
    OrbitIndiscernibleOn G (g.val ∘ I) Set.univ ∅ := by
  intro n p q hp hq
  obtain ⟨f,hf,_,d⟩ := ind n p q hp hq
  refine ⟨_,(g*(⟨f,hf⟩ : G)*g⁻¹).property,by simp,?_⟩
  intro i
  change g.val (f (g.val.symm (g.val (I (p i))))) = g.val (I (q i))
  rw [g.val.symm_apply_apply]
  exact congrArg g.val (d i)

theorem retained [Infinite α] (o : ∀ n, Finite (TupleOrbits G α n)) (k : ℕ) :
    ∃ b, ∀ W : Finset α, b ≤ W.card → ContainsRow G W k := by
  classical
  by_contra! no
  let P (n : ℕ) (v : Fin n → Fin 1 → α) := Function.Injective (fun i => v i 0) ∧
    ∃ W : Finset α, ¬ContainsRow G W k ∧ ∃ g : G, ∀ i, g.val (v i 0) ∈ W
  have inv (n) (v v') (g : G) (d : ∀ i j, g.val (v i j) = v' i j) (h : P n v) :
      P n v' := by
    obtain ⟨inj,W,bad,f,mem⟩ := h
    refine ⟨?_,W,bad,f*g⁻¹,?_⟩
    · intro i j e
      apply inj
      exact g.val.injective ((d i 0).trans (e.trans (d j 0).symm))
    · intro i
      change f.val (g.val.symm (v' i 0)) ∈ W
      rw [← d,g.val.symm_apply_apply]
      exact mem _
  have pull (n m) (v) (e : Fin m ↪o Fin n) (h : P n v) : P m (v ∘ e) := by
    obtain ⟨inj,W,bad,g,mem⟩ := h
    exact ⟨inj.comp e.injective,W,bad,g,fun i => mem (e i)⟩
  have possible (n) : ∃ v, P n v := by
    obtain ⟨W,hw,bad⟩ := no n
    let x := (Fin.castLEEmb hw).trans (W.equivFin.symm.toEmbedding)
    exact ⟨fun i _ => (x i).val,Subtype.val_injective.comp x.injective,
      W,bad,1,fun i => (x i).property⟩
  obtain ⟨J,ind,all⟩ := dense_em o 1 P inv pull possible
  let I (r : ℚ) := J r 0
  have diff (a b : ℚ) (lt : a < b) : I a ≠ I b := by
    let e : Fin 2 ↪o ℚ := OrderEmbedding.ofStrictMono (fun i => if i = 0 then a else b) (by
      intro i j h
      have ei : i = 0 := by omega
      have ej : j = 1 := by omega
      simpa [ei,ej])
    exact (all 2 e).1.ne (show (0 : Fin 2) ≠ 1 by decide)
  have inj : Function.Injective I := by
    intro a b eq
    exact le_antisymm (le_of_not_gt (fun h => diff _ _ h eq.symm))
      (le_of_not_gt (fun h => diff _ _ h eq))
  have hi : OrbitIndiscernibleOn G I Set.univ ∅ := by
    intro n p q _ _
    obtain ⟨g,fg,d⟩ := ind n p q
    exact ⟨g,g.property,fg,fun i => d i 0⟩
  let e := (nonempty_orderEmbedding_of_finite_infinite (Fin k) ℚ).some
  obtain ⟨_,W,bad,g,mem⟩ := all k e
  exact bad ⟨⟨g.val ∘ I,g.val.injective.comp inj⟩,shift_ind hi g,e,mem⟩

#print axioms retained
end KiwiLean.P25a
