module

public import Mathlib.Tactic

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open scoped Classical
variable {E : Type*} [DecidableEq E]

noncomputable def permitted (S : Finset E) (P : Finset E → Prop) : Finset (Finset E) :=
  S.powerset.filter P

omit [DecidableEq E] in
@[simp] theorem mem_permitted (S T : Finset E) (P : Finset E → Prop) :
    T ∈ permitted S P ↔ T ⊆ S ∧ P T := by simp [permitted]

theorem union_split (S T X : Finset E) (hx : X ⊆ S ∪ T) :
    X = (X ∩ S) ∪ (X ∩ T) := by
  ext i
  simp only [Finset.mem_union,Finset.mem_inter]
  exact ⟨fun h=>(Finset.mem_union.mp (hx h)).elim (fun hs=>Or.inl ⟨h,hs⟩) (fun ht=>Or.inr ⟨h,ht⟩),
    fun h=>h.elim And.left And.left⟩

theorem union_restrict_left {S T X Y : Finset E} (h : Disjoint S T)
    (hx : X ⊆ S) (hy : Y ⊆ T) :
    (X ∪ Y) ∩ S = X := by
  ext i
  simp only [Finset.mem_inter,Finset.mem_union]
  exact ⟨fun ⟨hxy,hs⟩=>hxy.elim id (fun hy₀=>(Finset.disjoint_left.mp h hs (hy hy₀)).elim),
    fun hxi=>⟨Or.inl hxi,hx hxi⟩⟩

theorem permitted_union_injective (S T : Finset E) (hd : Disjoint S T)
    (Q R : Finset E → Prop) :
    Set.InjOn (fun (xy : Finset E × Finset E) => xy.1 ∪ xy.2)
      ↑((permitted S Q).product (permitted T R)) := by
    let f (xy : Finset E × Finset E) := xy.1 ∪ xy.2
    intro x hx y hy he
    have H₁ := Finset.mem_product.mp (Finset.mem_coe.mp hx)
    have H₂ := Finset.mem_product.mp (Finset.mem_coe.mp hy)
    have xs := ((mem_permitted _ _ _).mp H₁.1).1
    have xt := ((mem_permitted _ _ _).mp H₁.2).1
    have ys := ((mem_permitted _ _ _).mp H₂.1).1
    have yt := ((mem_permitted _ _ _).mp H₂.2).1
    apply Prod.ext
    · calc
        x.1 = f x ∩ S := (union_restrict_left hd xs xt).symm
        _ = f y ∩ S := by change f x = f y at he; rw [he]
        _ = y.1 := union_restrict_left hd ys yt
    · calc
        x.2 = f x ∩ T := by simpa only [f,Finset.union_comm] using (union_restrict_left hd.symm xt xs).symm
        _ = f y ∩ T := by change f x = f y at he; rw [he]
        _ = y.2 := by simpa only [f,Finset.union_comm] using union_restrict_left hd.symm yt ys
/-- An inclusion between global colorings and componentwise colorings
is an equality as soon as the coloring counts factor. -/
theorem permitted_factor_of_card
    (S T : Finset E) (hd : Disjoint S T)
    (P Q R : Finset E → Prop)
    (hrestrict : ∀ X ⊆ S ∪ T, P X → Q (X ∩ S) ∧ R (X ∩ T))
    (hcard : (permitted (S ∪ T) P).card = (permitted S Q).card*(permitted T R).card) :
    permitted (S ∪ T) P =
      ((permitted S Q).product (permitted T R)).image (fun xy=>xy.1 ∪ xy.2) := by
  let f (xy : Finset E × Finset E) := xy.1 ∪ xy.2
  have K := permitted_union_injective S T hd Q R
  change _ = ((permitted S Q).product (permitted T R)).image f
  apply Finset.eq_of_subset_of_card_le ?_ ?_
  · intro X hX
    obtain ⟨hsub,hP⟩ := (mem_permitted _ _ _).mp hX
    obtain ⟨hQ,hR⟩ := hrestrict X hsub hP
    exact Finset.mem_image.mpr ⟨(X ∩ S,X ∩ T), Finset.mem_product.mpr
      ⟨(mem_permitted _ _ _).mpr ⟨Finset.inter_subset_right,hQ⟩,
       (mem_permitted _ _ _).mpr ⟨Finset.inter_subset_right,hR⟩⟩, (union_split S T X hsub).symm⟩
  · rw [Finset.card_image_of_injOn K]
    exact ((Finset.card_product (permitted S Q) (permitted T R)).trans hcard.symm).le

open scoped BigOperators

noncomputable def signedPermittedCount (S : Finset E) (P : Finset E → Prop) : ℤ :=
  ∑ X ∈ permitted S P, (-1:ℤ)^X.card

theorem signedPermittedCount_factor
    (S T : Finset E) (hd : Disjoint S T)
    (P Q R : Finset E → Prop)
    (hrestrict : ∀ X ⊆ S ∪ T, P X → Q (X ∩ S) ∧ R (X ∩ T))
    (hcard : (permitted (S ∪ T) P).card = (permitted S Q).card*(permitted T R).card) :
    signedPermittedCount (S ∪ T) P =
      signedPermittedCount S Q * signedPermittedCount T R := by
  unfold signedPermittedCount
  rw [permitted_factor_of_card S T hd P Q R hrestrict hcard,
    Finset.sum_image (permitted_union_injective S T hd Q R)]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [show (permitted S Q).product (permitted T R) = (permitted S Q) ×ˢ (permitted T R) from rfl,Finset.sum_product]
  apply Finset.sum_congr rfl
  intro X hx
  apply Finset.sum_congr rfl
  intro Y hy
  have hd' := hd.mono ((mem_permitted _ _ _).mp hx).1 ((mem_permitted _ _ _).mp hy).1
  rw [Finset.card_union_of_disjoint hd',pow_add]

#print axioms signedPermittedCount_factor
#print axioms permitted_factor_of_card
end KiwiLean.Speyer.Structure.Cells
