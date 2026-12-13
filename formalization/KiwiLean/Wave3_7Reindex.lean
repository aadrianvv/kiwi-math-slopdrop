import KiwiLean.Wave3_7LocalPlacement

/-! Transport prepared grafts across finite coordinate labels, so wedges with
different numbers of fibers can be placed in one ambient space. -/
namespace KiwiLean.Wave3_7
open Set
noncomputable section
variable {J K : Type*}

def coordImage (e : J ≃ K) (P : Set (J → ℝ)) : Set (K → ℝ) :=
  {y | (fun j => y (e j)) ∈ P}

def axes (R : Type*) [CommRing R] (e : J ≃ K) : (J → R) ≃ₗ[R] (K → R) :=
  LinearEquiv.piCongrLeft' R (fun _ => R) e

theorem axes_apply {R : Type*} [CommRing R] (e : J ≃ K) (x : J → R) (k : K) :
    axes R e x k = x (e.symm k) := rfl

private theorem axes_symm_apply {R : Type*} [CommRing R] (e : J ≃ K) (y : K → R) (j : J) :
    (axes R e).symm y j = y (e j) := by
  have h := congrFun ((axes R e).apply_symm_apply y) (e j)
  simpa only [axes_apply,e.symm_apply_apply] using h

theorem coordImage_eq_image (e : J ≃ K) (P : Set (J → ℝ)) : coordImage e P = axes ℝ e '' P := by
  ext y; constructor
  · intro h
    exact ⟨fun j => y (e j),h,by ext k; simp [axes_apply]⟩
  · rintro ⟨x,h,rfl⟩
    change (fun j => axes ℝ e x (e j)) ∈ P
    simpa [axes_apply] using h

/-- Permuting axes transports the same chart over all three coefficient rings. -/
def LatticeLinearEquiv.reindex (L : LatticeLinearEquiv J) (e : J ≃ K) :
    LatticeLinearEquiv K where
  integer := (axes ℤ e).symm.trans (L.integer.trans (axes ℤ e))
  rational := (axes ℚ e).symm.trans (L.rational.trans (axes ℚ e))
  real := (axes ℝ e).symm.trans (L.real.trans (axes ℝ e))
  int_cast := by
    intro z
    have h : (axes ℝ e).symm (castPoint z) = castPoint ((axes ℤ e).symm z) := by
      ext j
      simp only [axes_symm_apply,castPoint]
    change axes ℝ e (L.real ((axes ℝ e).symm (castPoint z))) = _
    rw [h,L.int_cast]
    rfl
  rat_cast := by
    intro z
    have h : (axes ℝ e).symm (rationalPoint z) = rationalPoint ((axes ℚ e).symm z) := by
      ext j
      simp only [axes_symm_apply,rationalPoint]
    change axes ℝ e (L.real ((axes ℝ e).symm (rationalPoint z))) = _
    rw [h,L.rat_cast]
    rfl

theorem LatticeLinearEquiv.place_reindex (L : LatticeLinearEquiv J) (e : J ≃ K)
    (t : J → ℤ) (x : K → ℝ) :
    (L.reindex e).place (axes ℤ e t) x = axes ℝ e (L.place t ((axes ℝ e).symm x)) := by
  rw [LatticeLinearEquiv.place_apply,LatticeLinearEquiv.place_apply,map_add]
  rfl

theorem coordImage_place (L : LatticeLinearEquiv J) (e : J ≃ K) (t : J → ℤ)
    (Q : Set (J → ℝ)) :
    (L.reindex e).place (axes ℤ e t) '' coordImage e Q = coordImage e (L.place t '' Q) := by
  rw [coordImage_eq_image e Q, coordImage_eq_image]
  rw [image_image, image_image]
  congr 1
  funext x
  rw [L.place_reindex,LinearEquiv.symm_apply_apply]

theorem coordImage_rational (e : J ≃ K) {P : Set (J → ℝ)} (hp : IsRationalPolytope P) :
    IsRationalPolytope (coordImage e P) := by
  classical
  obtain ⟨V,rfl⟩ := hp
  refine ⟨V.image (axes ℚ e),?_⟩
  rw [coordImage_eq_image,← LinearEquiv.coe_coe,LinearMap.image_convexHull,Finset.coe_image,image_image,image_image]
  rfl

theorem coordImage_integral (e : J ≃ K) {P : Set (J → ℝ)} (hp : IsIntegralPolytope P) :
    IsIntegralPolytope (coordImage e P) := by
  classical
  obtain ⟨V,rfl⟩ := hp
  refine ⟨V.image (axes ℤ e),?_⟩
  rw [coordImage_eq_image,← LinearEquiv.coe_coe,LinearMap.image_convexHull,Finset.coe_image,image_image,image_image]
  rfl

theorem coordImage_count (e : J ≃ K) (P : Set (J → ℝ)) (k : ℕ) :
    (dilatedLattice k (coordImage e P)).ncard = (dilatedLattice k P).ncard := by
  let f : dilatedLattice k (coordImage e P) ≃ dilatedLattice k P := {
    toFun y := ⟨fun j => y.val (e j),y.property⟩
    invFun x := ⟨fun j => x.val (e.symm j), by
      change (fun j => (k:ℝ)⁻¹*(x.val (e.symm (e j)):ℝ)) ∈ P
      simp only [e.symm_apply_apply]; exact x.property⟩
    left_inv y := by apply Subtype.ext; funext j; simp
    right_inv x := by apply Subtype.ext; funext j; simp }
  rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq]
  exact Nat.card_congr f

def PreparedOrthantGraft.reindex (e : J ≃ K) {Q} (D : PreparedOrthantGraft Q) :
    PreparedOrthantGraft (coordImage e Q) := by
  classical
  let g := axes ℝ e.symm
  let h := D.height.comp g.toLinearMap
  have gh (y : K → ℝ) : h y = D.height (fun j => y (e j)) := rfl
  have ort (y : K → ℝ) : y ∈ closedOrthant K ↔ (fun j => y (e j)) ∈ closedOrthant J := by
    exact e.surjective.forall
  have eqcap : graftCap h (coordImage e D.freeRegion) D.baseHeight =
      coordImage e (graftCap D.height D.freeRegion D.baseHeight) := rfl
  have eqbase : graftBase h (coordImage e D.freeRegion) D.baseHeight =
      coordImage e (graftBase D.height D.freeRegion D.baseHeight) := rfl
  have eqcorner : graftCorner h (closedOrthant K) D.cutHeight =
      coordImage e (graftCorner D.height (closedOrthant J) D.cutHeight) := by
    ext y; exact and_congr_left (fun _ => ort y)
  have eqsec : graftSection h (closedOrthant K) D.cutHeight =
      coordImage e (graftSection D.height (closedOrthant J) D.cutHeight) := by
    ext y; exact and_congr_left (fun _ => ort y)
  refine ⟨h,?_,D.baseHeight,D.cutHeight,coordImage e D.freeRegion,D.separated,
    ?_,?_,?_,eqcap ▸ coordImage_rational e D.capRational,eqbase ▸ coordImage_integral e D.baseIntegral,
    eqcorner ▸ coordImage_integral e D.cornerIntegral,eqsec ▸ coordImage_integral e D.sectionIntegral,?_,?_,?_⟩
  · intro _ j
    rw [gh]
    have eq : (fun t => (Pi.single j 1 : K → ℝ) (e t)) = Pi.single (e.symm j) 1 := by
      ext t
      by_cases hj : e t=j
      · have ht : t=e.symm j := e.eq_symm_apply.mpr hj
        simp [ht]
      · have ht : t≠e.symm j := fun ht => hj (e.eq_symm_apply.mp ht)
        simp [hj,ht]
    rw [eq]; exact D.heightPositive _
  · rw [coordImage_eq_image]; exact D.freeConvex.linear_image (axes ℝ e).toLinearMap
  · intro x hx
    rw [eqcorner]; exact D.capInCorner hx
  · intro x hx
    exact D.retainedInFree ⟨(ort x).mp hx.1,hx.2⟩
  · rw [eqcap,coordImage_eq_image]; exact D.capNonempty.image _
  · obtain ⟨L,t,ht⟩ := D.placement
    exact ⟨L.reindex e,axes ℤ e t,by rw [coordImage_place,ht,eqcap]⟩
  · intro k hk; rw [eqcap,coordImage_count,coordImage_count,D.count k hk]

#print axioms PreparedOrthantGraft.reindex
#print axioms coordImage_count
end
end KiwiLean.Wave3_7
