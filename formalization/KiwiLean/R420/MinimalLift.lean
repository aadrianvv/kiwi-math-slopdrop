module

public import KiwiLean.R420.Lifted

public section

/-! # Vertex dichotomy for a minimal nontrivial lift

Choose a nonzero common subalgebra of least dimension. At a vertex,
if the extra rows are not all affine on the star, the image of the
tangent product spans a proper subspace. The commuting multiplications
therefore have a common annihilator. Mixed associativity makes the
annihilator a smaller common subalgebra unless the entire product is zero.
-/
noncomputable section
namespace KiwiLean.R420.Lifted
open Module
set_option autoImplicit false

variable {V K T : Type*} [Field K] [AddCommGroup T] [Module K T]
    {B : Submodule K (V → K)} {adj : V → V → Prop} (P : Lifted B adj T)

@[expose] def Minimal (E : Submodule K T) : Prop :=
  P.Closed E ∧ E ≠ ⊥ ∧ ∀ W : Submodule K T, P.Closed W → W ≠ ⊥ → W ≤ E → E ≤ W

theorem minimal_exists [FiniteDimensional K T] [Nontrivial T] :
    ∃ E, P.Minimal E := by
  obtain ⟨E,⟨c,n⟩,m⟩ := wellFounded_lt.has_min
    {E : Submodule K T | P.Closed E ∧ E ≠ ⊥}
    ⟨⊤,fun _ _ _ _ _ => Submodule.mem_top,top_ne_bot⟩
  exact ⟨E,c,n,fun W h hn he => by_contra (fun bad => m _ ⟨h,hn⟩ (lt_of_le_not_ge he bad))⟩

@[expose] def onStar (v : V) : Submodule K T where
  carrier := {x | ∃ b ∈ B, ∀ w, adj v w → P.z w x = b w}
  zero_mem' := ⟨0,B.zero_mem,fun w _ => map_zero _⟩
  add_mem' := by
    rintro x y ⟨a,ha,e⟩ ⟨b,hb,g⟩
    exact ⟨a+b,B.add_mem ha hb,fun w h => by rw [map_add,e w h,g w h,Pi.add_apply]⟩
  smul_mem' := by
    rintro c x ⟨a,ha,e⟩
    exact ⟨c • a,B.smul_mem _ ha,fun w h => by rw [map_smul,e w h,Pi.smul_apply]⟩

@[expose] def Cone (E : Submodule K T) (v : V) : Prop :=
  ∀ x ∈ E, ∀ y ∈ E, P.tangent v x y = 0

theorem tangent_mem (v : V) (x y : T) : P.tangent v x y ∈ P.onStar v :=
  ⟨_,B.neg_mem (B.add_mem (P.baseA (P.z v) x y) (P.baseQ v x y)),
    fun w e => P.residual v w e _ _⟩

variable {P} {E : Submodule K T} (h : P.Minimal E)
    (refl : ∀ v, adj v v)
    (star : ∀ v, ∀ b ∈ B, (∀ w, adj v w → b w = 0) → b = 0)

include h refl star in
theorem Minimal.dichotomy [CharZero K] [FiniteDimensional K T] (v : V) :
    E ≤ P.onStar v ∨ P.Cone E v := by
  by_cases reg : E ≤ P.onStar v
  · exact Or.inl reg
  right
  let M (x : E) : End K E :=
    ((P.tangent v x).comp E.subtype).codRestrict E
      (fun y => h.1.tangent v x.property y.property)
  have comm (x y t : E) : M x (M y t) = M y (M x t) := by
    apply Subtype.ext
    change P.tangent v x (P.tangent v y t) = P.tangent v y (P.tangent v x t)
    rw [← P.tangent_assoc refl,← P.tangent_assoc refl,P.tangent_symm v x y]
  have proper : (P.onStar v).comap E.subtype ≠ ⊤ := by
    intro eq
    apply reg
    intro x hx
    exact (show (⟨x,hx⟩ : E) ∈ (P.onStar v).comap E.subtype by rw [eq]; exact Submodule.mem_top)
  obtain ⟨x,nz,ann⟩ := Annihilator.common comm proper (fun i y => P.tangent_mem v i y)
  have mem : (x:T) ∈ P.annihilator E v := by
    refine ⟨x.property,fun y hy => ?_⟩
    rw [P.tangent_symm]
    exact congrArg Subtype.val (ann ⟨y,hy⟩)
  have ne : P.annihilator E v ≠ ⊥ := by
    intro eq
    rw [eq] at mem
    exact nz (Subtype.ext mem)
  have inc := h.2.2 _ (h.1.annihilator star v) ne (fun _ hx => hx.1)
  exact fun _ hx => (inc hx).2

#print axioms Minimal.dichotomy
end KiwiLean.R420.Lifted
