module

public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Push

@[expose] public section

/-! Wave 19.1: necessary denominators for invariant triangulations of
products of regular simplices, and the exponent-two counterexample.
Sufficiency/regularity and the separate effectiveness clause are not
formalized here. -/

namespace KiwiLean.Wave19_1
noncomputable section

private def corners {V W : Type*} (x x' : V) (y y' : W) (p : Bool × Bool) : V × W :=
  (if p.1 then x else x', if p.2 then y else y')

private theorem corners_inj {V W : Type*} {x x' : V} {y y' : W}
    (hx : x ≠ x') (hy : y ≠ y') : Function.Injective (corners x x' y y') := by
  rintro ⟨i,j⟩ ⟨u,v⟩ h
  have ha := congrArg Prod.fst h
  have hb := congrArg Prod.snd h
  cases i <;> cases j <;> cases u <;> cases v <;> simp_all [corners,Ne.symm]

theorem no_rectangle {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module ℝ V] [Module ℝ W] {S : Set (V×W)}
    (hS : AffineIndepOn ℝ id S)
    {x x' : V} {y y' : W} (hx : x ≠ x') (hy : y ≠ y')
    (h0 : (x,y) ∈ S) (h1 : (x',y) ∈ S)
    (h2 : (x,y') ∈ S) (h3 : (x',y') ∈ S) : False := by
  let f (p : Bool × Bool) : S := ⟨corners x x' y y' p, by
    obtain ⟨i,j⟩ := p
    cases i <;> cases j <;> first | exact h0 | exact h1 | exact h2 | exact h3⟩
  have hf : Function.Injective f := fun _ _ he =>
    corners_inj hx hy (congrArg Subtype.val he)
  have hA : AffineIndependent ℝ (corners x x' y y') :=
    (hS.affineIndependent.comp_embedding ⟨f,hf⟩)
  let w (p : Bool × Bool) : ℝ := if p.1 = p.2 then 1 else -1
  have hw : ∑ p, w p = 0 := by
    rw [Fintype.sum_prod_type]
    simp [w]
  have hw' : ∑ p, w p • corners x x' y y' p = 0 := by
    rw [Fintype.sum_prod_type]
    simp [w,corners]
    abel
  have hz := hA.eq_zero_of_sum_eq_zero hw hw' (true,true) (Finset.mem_univ _)
  norm_num [w] at hz

#print axioms no_rectangle

def shift {H : Type*} [Group H] (g : H) (x : H → ℝ) : H → ℝ :=
  fun i => x (g⁻¹ * i)

theorem layout_fixed_coordinate {H : Type*} [Group H] [Fintype H] (x : H → ℝ)
    (hx : ∀ g, shift g x = x) (hSum : ∑ i, x i = 1) (N : ℕ) (hN : 0 < N)
    (hgrid : ∀ i, ∃ z : ℤ, x i = (z : ℝ)/(N : ℝ)) :
    Fintype.card H ∣ N := by
  have hc (i : H) : x i = x 1 := by
    have hh := congrFun (hx i) i
    simpa [shift] using hh.symm
  have hcard : (Fintype.card H : ℝ) * x 1 = 1 := by
    simp_rw [hc] at hSum
    simpa [nsmul_eq_mul] using hSum
  obtain ⟨z,hz⟩ := hgrid 1
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hN)
  rw [hz] at hcard
  have he : (Fintype.card H : ℝ)*(z : ℝ) = (N : ℝ) := by
    rw [← mul_div_assoc] at hcard
    exact (div_eq_iff hN0).mp hcard |>.trans (one_mul _)
  have he' : (Fintype.card H : ℤ)*z = (N : ℤ) := by exact_mod_cast he
  exact_mod_cast (show (Fintype.card H : ℤ) ∣ (N : ℤ) from ⟨z,he'.symm⟩)

theorem invariant_simplex_denominator {H : Type*} [Group H] [Fintype H]
    (S : Set ((H → ℝ) × (H → ℝ))) (hS : AffineIndepOn ℝ id S)
    (x y : H → ℝ) (hp : (x,y) ∈ S)
    (hi : ∀ g h : H, (shift g x,shift h y) ∈ S)
    (hx : ∑ i, x i = 1) (hy : ∑ i, y i = 1) (N : ℕ) (hN : 0 < N)
    (hgx : ∀ i, ∃ z : ℤ, x i = (z : ℝ)/(N : ℝ))
    (hgy : ∀ i, ∃ z : ℤ, y i = (z : ℝ)/(N : ℝ)) :
    Fintype.card H ∣ N := by
  classical
  by_cases h : ∀ g, shift g x = x
  · exact layout_fixed_coordinate x h hx N hN hgx
  · push Not at h
    obtain ⟨g,hg⟩ := h
    have hf (a : H → ℝ) : shift (1:H) a = a := by ext i; simp [shift]
    have hy' (t : H) : shift t y = y := by
      by_contra ht
      apply no_rectangle hS (Ne.symm hg) (Ne.symm ht) hp
      · simpa only [hf] using hi g 1
      · simpa only [hf] using hi 1 t
      · exact hi g t
    exact layout_fixed_coordinate y hy' hy N hN hgy

#print axioms invariant_simplex_denominator

abbrev PairSpace (H : Type*) := (H → ℝ) × (H → ℝ)

def shiftPair {H : Type*} [Group H] (g h : H) : PairSpace H →ₗ[ℝ] PairSpace H where
  toFun p := (shift g p.1,shift h p.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def barycenter (H : Type*) [Fintype H] : PairSpace H :=
  (fun _ => 1/(Fintype.card H:ℝ),fun _ => 1/(Fintype.card H:ℝ))

theorem common_face_invariant {H : Type*} [Group H] [Fintype H]
    (K : Geometry.SimplicialComplex ℝ (PairSpace H))
    (hcover : barycenter H ∈ K.space)
    (hinv : ∀ (s : Finset (PairSpace H)), s ∈ K.faces →
      ∀ g h : H, s.image (shiftPair g h) ∈ K.faces) :
    ∃ s ∈ K.faces, ∀ g h : H, s.image (shiftPair g h) = s := by
  classical
  let P (n : ℕ) := ∃ s ∈ K.faces, barycenter H ∈ convexHull ℝ (s : Set (PairSpace H)) ∧ s.card = n
  have hex : ∃ n, P n := by
    obtain ⟨s,hs,hb⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hcover
    exact ⟨s.card,s,hs,hb,rfl⟩
  obtain ⟨s,hs,hsb,hsc⟩ := Nat.find_spec hex
  refine ⟨s,hs,?_⟩
  intro g h
  let t := s.image (shiftPair g h)
  have ht : t ∈ K.faces := hinv s hs g h
  have htb : barycenter H ∈ convexHull ℝ (t : Set (PairSpace H)) := by
    rw [show (t : Set (PairSpace H)) = (shiftPair g h) '' (s : Set (PairSpace H)) by simp [t],
      ← (shiftPair g h).image_convexHull]
    exact ⟨barycenter H,hsb,rfl⟩
  have hI : barycenter H ∈ convexHull ℝ (↑(s ∩ t) : Set (PairSpace H)) := by
    simpa only [Finset.coe_inter] using K.inter_subset_convexHull hs ht ⟨hsb,htb⟩
  have hI' : (s ∩ t).Nonempty := by
    obtain ⟨p,hp⟩ := convexHull_nonempty_iff.mp ⟨barycenter H,hI⟩
    exact ⟨p,hp⟩
  have hFace : s ∩ t ∈ K.faces := K.down_closed hs Finset.inter_subset_left hI'
  have hMin : Nat.find hex ≤ (s ∩ t).card := Nat.find_min' hex ⟨s∩t,hFace,hI,rfl⟩
  have hEq : s ∩ t = s := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (hsc ▸ hMin)
  have hSub : s ⊆ t := hEq ▸ Finset.inter_subset_right
  exact (Finset.eq_of_subset_of_card_le hSub Finset.card_image_le).symm

#print axioms common_face_invariant

theorem triangulation_denominator_necessary {H : Type*} [Group H] [Fintype H]
    (K : Geometry.SimplicialComplex ℝ (PairSpace H))
    (hcover : barycenter H ∈ K.space)
    (hinv : ∀ (s : Finset (PairSpace H)), s ∈ K.faces →
      ∀ g h : H, s.image (shiftPair g h) ∈ K.faces)
    (N : ℕ) (hN : 0 < N)
    (hvert : ∀ (s : Finset (PairSpace H)), s ∈ K.faces →
      ∀ p ∈ s, (∑ i, p.1 i = 1) ∧ (∑ i, p.2 i = 1) ∧
        (∀ i, ∃ z : ℤ, p.1 i = (z : ℝ)/(N : ℝ)) ∧
        (∀ i, ∃ z : ℤ, p.2 i = (z : ℝ)/(N : ℝ))) :
    Fintype.card H ∣ N := by
  classical
  obtain ⟨s,hs,hh⟩ := common_face_invariant K hcover hinv
  obtain ⟨⟨x,y⟩,hp⟩ := K.nonempty_of_mem_faces hs
  obtain ⟨hx,hy,hgx,hgy⟩ := hvert s hs (x,y) hp
  have hI : AffineIndepOn ℝ id (s : Set (PairSpace H)) :=
    K.indep hs
  apply invariant_simplex_denominator (s : Set (PairSpace H)) hI x y hp _ hx hy N hN hgx hgy
  intro g h
  have he : shiftPair g h (x,y) ∈ s.image (shiftPair g h) :=
    Finset.mem_image_of_mem _ hp
  rw [hh g h] at he
  exact he

abbrev Klein := Multiplicative (Fin 2 → ZMod 2)

theorem klein_size : Fintype.card Klein = 4 := by
  change Fintype.card (Fin 2 → ZMod 2) = 4
  simp

theorem klein_pair_exponent_two :
    (∀ g : Klein × Klein, g^2 = 1) ∧ (∃ g : Klein × Klein, g ≠ 1) := by
  decide +kernel

/-- At the exponent-two lattice, the standard product of the two regular
    Klein simplices has no invariant triangulation. -/
theorem no_half_lattice
    (K : Geometry.SimplicialComplex ℝ (PairSpace Klein))
    (hcover : barycenter Klein ∈ K.space)
    (hinv : ∀ (s : Finset (PairSpace Klein)), s ∈ K.faces →
      ∀ g h : Klein, s.image (shiftPair g h) ∈ K.faces)
    (hvert : ∀ (s : Finset (PairSpace Klein)), s ∈ K.faces →
      ∀ p ∈ s, (∑ i, p.1 i = 1) ∧ (∑ i, p.2 i = 1) ∧
        (∀ i, ∃ z : ℤ, p.1 i = (z : ℝ)/2) ∧
        (∀ i, ∃ z : ℤ, p.2 i = (z : ℝ)/2)) : False := by
  have hn := triangulation_denominator_necessary K hcover hinv 2 (by decide) hvert
  rw [klein_size] at hn
  omega

#print axioms triangulation_denominator_necessary
#print axioms no_half_lattice

def productSimplex (H : Type*) [Fintype H] : Set (PairSpace H) :=
  {p | (∀ i, 0 ≤ p.1 i) ∧ (∀ i, 0 ≤ p.2 i) ∧ (∑ i, p.1 i = 1) ∧ (∑ i, p.2 i = 1)}

theorem barycenter_in_productSimplex (H : Type*) [Fintype H] [Nonempty H] :
    barycenter H ∈ productSimplex H := by
  have hc : (Fintype.card H : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hh : (∑ _ : H, 1/(Fintype.card H : ℝ)) = 1 := by
    simp [nsmul_eq_mul,hc]
  exact ⟨fun _ => by change 0 ≤ 1/(Fintype.card H:ℝ); positivity,
    fun _ => by change 0 ≤ 1/(Fintype.card H:ℝ); positivity,hh,hh⟩

/-- Stapledon's exponent-two clause fails for the regular product of two
    three-dimensional simplices. K is any geometric simplicial complex
    triangulating the standard product, with invariant face vertex sets. -/
theorem stapledon_exponent_two_counterexample
    (K : Geometry.SimplicialComplex ℝ (PairSpace Klein))
    (htri : K.space = productSimplex Klein)
    (hinv : ∀ (s : Finset (PairSpace Klein)), s ∈ K.faces →
      ∀ g h : Klein, s.image (shiftPair g h) ∈ K.faces)
    (hgrid : ∀ (s : Finset (PairSpace Klein)), s ∈ K.faces →
      ∀ p ∈ s, (∀ i, ∃ z : ℤ, p.1 i = (z : ℝ)/2) ∧
        (∀ i, ∃ z : ℤ, p.2 i = (z : ℝ)/2)) : False := by
  refine no_half_lattice K (htri.symm ▸ barycenter_in_productSimplex Klein) hinv ?_
  intro s hs p hp
  have hP : p ∈ productSimplex Klein := htri ▸ K.subset_space hs hp
  exact ⟨hP.2.2.1,hP.2.2.2,hgrid s hs p hp⟩

#print axioms stapledon_exponent_two_counterexample
end
end KiwiLean.Wave19_1
