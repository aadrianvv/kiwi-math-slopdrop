import AffineCellSparsityHandoff
import RayAffineResidueFloor

namespace KiwiLean.P3a
open scoped BigOperators Classical

def IntAffine.negateGuard {σ : Type*} (p : IntAffine σ) : IntAffine σ where
  slope := fun j => -p.slope j
  intercept := -p.intercept-1

theorem affine_negate_guard_iff {σ : Type*} [Fintype σ]
    (p : IntAffine σ) (x : σ→ℤ) :
    0≤p.negateGuard.eval x ↔ p.eval x<0 := by
  simp only [IntAffine.eval,IntAffine.negateGuard,neg_mul,Finset.sum_neg_distrib]
  omega

structure AffinePolyPiece (σ : Type*) where
  guards : Finset (IntAffine σ)
  value : MvPolynomial σ ℚ

noncomputable def AffinePolyPiece.eval {σ : Type*} [Fintype σ]
    (p : AffinePolyPiece σ) (x : σ→ℤ) : ℚ :=
  if ∀ g∈p.guards,0≤g.eval x then MvPolynomial.eval (fun i => (x i:ℚ)) p.value else 0

noncomputable def affineTrueMask {σ : Type*} [Fintype σ]
    (G : Finset (IntAffine σ)) (x : σ→ℤ) :=
  G.filter (fun g => 0≤g.eval x)

noncomputable def affineMaskGuards {σ : Type*}
    (G B : Finset (IntAffine σ)) : Finset (IntAffine σ) :=
  B ∪ (G\B).image IntAffine.negateGuard

theorem affine_mask_guards_iff {σ : Type*} [Fintype σ]
    (G B : Finset (IntAffine σ)) (hB : B⊆G) (x : σ→ℤ) :
    (∀ g∈affineMaskGuards G B,0≤g.eval x) ↔ B=affineTrueMask G x := by
  classical
  constructor
  · intro h
    ext g
    rw [affineTrueMask,Finset.mem_filter]
    constructor
    · intro hg
      exact ⟨hB hg,h g (Finset.mem_union.mpr (Or.inl hg))⟩
    · rintro ⟨hg,hx⟩
      by_contra hb
      have H : g.negateGuard∈affineMaskGuards G B :=
        Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hg,hb⟩)))
      exact not_lt_of_ge hx ((affine_negate_guard_iff g x).mp (h _ H))
  · rintro rfl g hg
    rcases Finset.mem_union.mp hg with hg | hg
    · exact (Finset.mem_filter.mp hg).2
    · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hg
      apply (affine_negate_guard_iff p x).mpr
      by_contra! h
      exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp).1,h⟩)

theorem affine_poly_sum_on_mask {σ ι : Type*} [Fintype σ]
    (I : Finset ι) (F : ι→AffinePolyPiece σ) (G : Finset (IntAffine σ))
    (hG : ∀ i∈I,(F i).guards⊆G) (B : Finset (IntAffine σ)) (hB : B⊆G) (x : σ→ℤ)
    (hx : ∀ g∈affineMaskGuards G B,0≤g.eval x) :
    (∑ i∈I,(F i).eval x) =
      MvPolynomial.eval (fun j => (x j:ℚ)) (∑ i∈I.filter (fun i => (F i).guards⊆B),(F i).value) := by
  classical
  rw [map_sum,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  unfold AffinePolyPiece.eval
  have H := (affine_mask_guards_iff G B hB x).mp hx
  have hh : (∀ g∈(F i).guards,0≤g.eval x) ↔ (F i).guards⊆B := by
    rw [H]
    exact ⟨fun h g hg => Finset.mem_filter.mpr ⟨hG i hi hg,h g hg⟩,
      fun h g hg => (Finset.mem_filter.mp (h hg)).2⟩
  by_cases h : (F i).guards⊆B
  · rw [ite_eq_left h,ite_eq_left (hh.mpr h)]
  · rw [ite_eq_right h,ite_eq_right (fun k => h (hh.mp k))]

#print axioms affine_poly_sum_on_mask
end KiwiLean.P3a
