module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerSumCoordinates

@[expose] public section
namespace KiwiLean.Speyer.Structure
open Set Matroid
open scoped BigOperators Classical MonoidAlgebra
variable {m n k : ℕ}

theorem joinReal_injective (e : Fin (m+1) ⊕ Fin (n+1) ≃ Fin (k+1)) :
    Function.Injective (joinReal e) := by
  intro p q H
  apply Prod.ext
  · apply Subtype.ext; funext j
    have H' := congrArg (fun x : RealZeroSum k => x.val (e (.inl j))) H
    simpa [joinReal,joinVec] using H'
  · apply Subtype.ext; funext j
    have H' := congrArg (fun x : RealZeroSum k => x.val (e (.inr j))) H
    simpa [joinReal,joinVec] using H'

theorem rootInSum_of_realInSum (e : Fin (m+1) ⊕ Fin (n+1) ≃ Fin (k+1))
    (x : RootLattice k) (hx : rootEmbed k (Additive.ofMul x) ∈ Set.range (joinReal e)) :
    ∃ y, joinRoot e y = x := by
  obtain ⟨p,hp⟩ := hx
  let a (i : Fin (m+1)) := x.toAdd.val (e (.inl i))
  let b (i : Fin (n+1)) := x.toAdd.val (e (.inr i))
  have ea (i : Fin (m+1)) : (a i : ℝ) = p.1.val i := by
    have K := congrArg (fun y : RealZeroSum k => y.val (e (.inl i))) hp
    change Sum.elim p.1.val p.2.val (e.symm (e (.inl i))) = (a i : ℝ) at K
    rw [e.symm_apply_apply] at K
    exact K.symm
  have eb (i : Fin (n+1)) : (b i : ℝ) = p.2.val i := by
    have K := congrArg (fun y : RealZeroSum k => y.val (e (.inr i))) hp
    change Sum.elim p.1.val p.2.val (e.symm (e (.inr i))) = (b i : ℝ) at K
    rw [e.symm_apply_apply] at K
    exact K.symm
  have ha : ∑ i,a i = 0 := by
    exact_mod_cast (show ∑ i, (a i : ℝ) = 0 by simp_rw [ea]; exact p.1.property)
  have hb : ∑ i,b i = 0 := by
    exact_mod_cast (show ∑ i, (b i : ℝ) = 0 by simp_rw [eb]; exact p.2.property)
  refine ⟨(Multiplicative.ofAdd (⟨a,ha⟩ : ZeroSumVec m ℤ),
    Multiplicative.ofAdd (⟨b,hb⟩ : ZeroSumVec n ℤ)),?_⟩
  apply congrArg Multiplicative.ofAdd
  apply Subtype.ext; funext j
  change Sum.elim a b (e.symm j) = x.toAdd.val j
  obtain ⟨i,rfl⟩ := e.surjective j
  cases i <;> simp [a,b]

theorem tangentAt_image_of_inj {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (L : V →ₗ[ℝ] W)
    (hL : Function.Injective L) (S : Set V) (x : V) :
    tangentAt (L '' S) (L x) = L '' tangentAt S x := by
  ext v
  constructor
  · rintro ⟨⟨x',hx',he⟩,s,hs,⟨y,hy,hy'⟩⟩
    obtain rfl := hL he
    have sz : s ≠ 0 := hs.ne'
    have hV : L (s⁻¹ • (y-x')) = v := by
      rw [map_smul,map_sub,hy',add_sub_cancel_left,smul_smul,inv_mul_cancel₀ sz,one_smul]
    refine ⟨s⁻¹ • (y-x'),⟨hx',s,hs,?_⟩,hV⟩
    rwa [smul_smul,mul_inv_cancel₀ sz,one_smul,add_sub_cancel]
  · rintro ⟨w,⟨hx,s,hs,h⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,s,hs,⟨x+s • w,h,by rw [map_add,map_smul]⟩⟩

#print axioms rootInSum_of_realInSum
#print axioms tangentAt_image_of_inj
end KiwiLean.Speyer.Structure
