module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerOrientations

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Matroid
open scoped BigOperators Classical MonoidAlgebra
variable {n : ℕ} {K : Type*} [Field K]

theorem opposite_root_eval (φ : ℚ[RootLattice n] →+* K)
    (hφ : ∀ i j : Fin (n+1), i ≠ j → φ (rootDifference (latticeRoot i j)) ≠ 0)
    (C : ConvexCone ℝ (RealZeroSum n)) {i j : Fin (n+1)} (hne : i ≠ j)
    (h : (rootVector i j : RealZeroSum n) ∈ C)
    (h' : -(rootVector i j : RealZeroSum n) ∈ C) :
    ∃ w : EvalWitness etaLattice φ (polarLattice (rootEmbed n) C), w.value = 0 := by
  let g := latticeRoot i j
  let u : RealZeroSum n := rootVector i j
  have hp (x : RootLattice n) :
      polarLattice (rootEmbed n) C x = polarLattice (rootEmbed n) C (g⁻¹*x) := by
    have H : rootEmbed n (Additive.ofMul (g⁻¹*x)) =
        rootEmbed n (Additive.ofMul x)-u := by
      change rootEmbed n (-Additive.ofMul g+Additive.ofMul x) = _
      rw [map_add,map_neg,show rootEmbed n (Additive.ofMul g) = u from rootEmbed_root i j]
      abel
    unfold polarLattice
    rw [H]
    have hm : rootEmbed n (Additive.ofMul x) ∈ C ↔
        rootEmbed n (Additive.ofMul x)-u ∈ C := by
      constructor
      · intro hh
        rw [sub_eq_add_neg]
        exact C.add_mem hh h'
      · intro hh
        have H' := C.add_mem hh h
        rwa [sub_add_cancel] at H'
    by_cases Hx : rootEmbed n (Additive.ofMul x) ∈ C
    · simp [indicator,Hx,hm.mp Hx]
    · have Hr : rootEmbed n (Additive.ofMul x)-u ∉ C := fun h => Hx (hm.mpr h)
      simp [indicator,Hx,Hr]
  exact ⟨periodicEval φ _ g hp (hφ i j hne),periodicEval_value φ _ g hp (hφ i j hne)⟩

noncomputable def leafRays (M : Matroid (Fin (n+1))) {B : Set (Fin (n+1))} (hB : M.IsBase B)
    (O : Finset (EdgeIndex n)) : Set (RealZeroSum n) :=
  signedRays (rootEmbed n) edgeRoot Finset.univ O ∪ basisRays M hB

theorem root_mem_leaf {M : Matroid (Fin (n+1))} {B : Set (Fin (n+1))} {hB : M.IsBase B}
    {O : Finset (EdgeIndex n)} {i j : Fin (n+1)} (h : orientation O i j) :
    (rootVector i j : RealZeroSum n) ∈ leafRays M hB O := by
  unfold leafRays
  rw [signedRays_orientation]
  exact Or.inl ⟨i,j,h,rfl⟩

theorem cycle_leaf_zero (φ : ℚ[RootLattice n] →+* K)
    (hφ : ∀ i j : Fin (n+1), i ≠ j → φ (rootDifference (latticeRoot i j)) ≠ 0)
    {M : Matroid (Fin (n+1))} {B : Set (Fin (n+1))} (hB : M.IsBase B)
    {O : Finset (EdgeIndex n)} {i j k : Fin (n+1)}
    (hi : orientation O i j) (hj : orientation O j k) (hk : orientation O k i) :
    ∃ w : EvalWitness etaLattice φ (polarLattice (rootEmbed n) (generatedCone (leafRays M hB O))),
      w.value = 0 := by
  have hne : i ≠ j := by rintro rfl; exact orientation_irrefl _ _ hi
  let C := generatedCone (leafRays M hB O)
  have h₁ : (rootVector i j : RealZeroSum n) ∈ C := mem_generated (V:=RealZeroSum n) _ (root_mem_leaf hi)
  have h₂ : (rootVector j k : RealZeroSum n) ∈ C := mem_generated (V:=RealZeroSum n) _ (root_mem_leaf hj)
  have h₃ : (rootVector k i : RealZeroSum n) ∈ C := mem_generated (V:=RealZeroSum n) _ (root_mem_leaf hk)
  have H := C.add_mem h₂ h₃
  let f (a b : Fin (n+1)) : RealZeroSum n := rootVector a b
  have he : f j k + f k i = -f i j := by
    exact add_eq_zero_iff_eq_neg.mp (rootVector_triangle (K:=ℝ) j k i)
  exact opposite_root_eval φ hφ C hne h₁ (he ▸ H)

noncomputable def orderedHilbert (φ : ℚ[RootLattice n] →+* K) (s : FinOrder (n+1)) : K :=
  (∏ k : Fin n, φ (rootDifference (latticeRoot (s k.castSucc) (s k.succ))))⁻¹

theorem order_leaf_value (φ : ℚ[RootLattice n] →+* K)
    (hφ : ∀ i j : Fin (n+1), i ≠ j → φ (rootDifference (latticeRoot i j)) ≠ 0)
    {M : Matroid (Fin (n+1))} (hM : M.E = Set.univ) {B : Set (Fin (n+1))} (hB : M.IsBase B)
    {O : Finset (EdgeIndex n)} (s : FinOrder (n+1))
    (hs : ∀ i j, orientation O i j ↔ atPos s i < atPos s j) :
    ∃ w : EvalWitness etaLattice φ (polarLattice (rootEmbed n) (generatedCone (leafRays M hB O))),
      w.value = if B = greedyPrefixSet M s (n+1) then orderedHilbert φ s else 0 := by
  classical
  by_cases h : B = greedyPrefixSet M s (n+1)
  · rw [ite_eq_left h]
    have hCone : generatedCone (leafRays M hB O) = nonnegativeChart (realPrefixChart s) := by
      apply generated_eq_of_adjacent_and_nonnegative s
      · intro v hv
        unfold leafRays at hv
        rw [signedRays_orientation] at hv
        rcases hv with ⟨i,j,hi,rfl⟩ | hvr
        · exact order_root_nonnegative s ((hs i j).mp hi).le
        · subst B
          exact greedy_basisRays_nonnegative M s hM _ hvr
      · intro k
        apply root_mem_leaf
        apply (hs _ _).mpr
        simp [atPos]
    rw [hCone]
    exact geometricOrthantWitness s φ hφ
  · rw [ite_eq_right h]
    obtain ⟨i,hi,j,hj,hij,hE⟩ := nongreedy_has_cross_exchange M s hM hB h
    let C := generatedCone (leafRays M hB O)
    have h₁ : (rootVector i j : RealZeroSum n) ∈ C :=
      mem_generated (V:=RealZeroSum n) _ (Or.inr (root_mem_basisRays_of_exchange M hB hi hj hE))
    have h₂ : (rootVector j i : RealZeroSum n) ∈ C :=
      mem_generated (V:=RealZeroSum n) _ (root_mem_leaf ((hs j i).mpr hij))
    have hne : i ≠ j := fun hh => hj (hh ▸ hi)
    exact opposite_root_eval φ hφ C hne h₁ ((congrArg (fun z : RealZeroSum n => z ∈ C) (realRootVector_reverse i j)).mpr h₂)

#print axioms order_leaf_value
#print axioms cycle_leaf_zero
end KiwiLean.Speyer.Structure
