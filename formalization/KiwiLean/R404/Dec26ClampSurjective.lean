import KiwiLean.R404.Dec26GridClamp
/-! The clamped square covers each ENTIRE original rectangle side:
there is no truncation of the long or short side. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual
open Set
open scoped Classical
noncomputable section

theorem clamp_side_surjective (a b l h:ℤ)(w:a<b)(v:l<h)
    (N:ℤ)(bigx:b-a≤N)(bigy:h-l≤N):
    (∀y∈Icc l h,∃z:Site,z∈latticeAxisRectangle 0 N 0 N ∧ z.1=0 ∧ clamp a b l h z=(a,y)) ∧
    (∀y∈Icc l h,∃z:Site,z∈latticeAxisRectangle 0 N 0 N ∧ z.1=N ∧ clamp a b l h z=(b,y)) ∧
    (∀x∈Icc a b,∃z:Site,z∈latticeAxisRectangle 0 N 0 N ∧ z.2=0 ∧ clamp a b l h z=(x,l)) ∧
    (∀x∈Icc a b,∃z:Site,z∈latticeAxisRectangle 0 N 0 N ∧ z.2=N ∧ clamp a b l h z=(x,h)):=by
  refine ⟨?_,?_,?_,?_⟩
  · rintro y ⟨ly,yh⟩
    refine ⟨(0,y-l),?_,rfl,?_⟩
    · change 0≤(0:ℤ) ∧ 0≤N ∧ 0≤y-l ∧ y-l≤N;omega
    simp only [clamp,Prod.mk.injEq];omega
  · rintro y ⟨ly,yh⟩
    refine ⟨(N,y-l),?_,rfl,?_⟩
    · change 0≤N ∧ N≤N ∧ 0≤y-l ∧ y-l≤N;omega
    simp only [clamp,Prod.mk.injEq];omega
  · rintro x ⟨ax,xb⟩
    refine ⟨(x-a,0),?_,rfl,?_⟩
    · change 0≤x-a ∧ x-a≤N ∧ 0≤(0:ℤ) ∧ 0≤N;omega
    simp only [clamp,Prod.mk.injEq];omega
  rintro x ⟨ax,xb⟩
  refine ⟨(x-a,N),?_,rfl,?_⟩
  · change 0≤x-a ∧ x-a≤N ∧ 0≤N ∧ N≤N;omega
  simp only [clamp,Prod.mk.injEq];omega

#print axioms clamp_side_surjective
end
end KiwiLean.R404.Triangular.Drive.BankDual
