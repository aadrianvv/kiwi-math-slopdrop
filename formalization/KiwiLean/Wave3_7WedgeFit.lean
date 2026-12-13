import KiwiLean.Wave3_7WedgeBody
import KiwiLean.Wave3_7LocalPlacement

/-! Every actual positive wedge dilation used by the period prescription admits
the prepared lattice graft, including a count-preserving placement. -/
namespace KiwiLean.Wave3_7
open Finset Set
noncomputable section

private abbrev Face (n i : ℕ) := (Fin n ⊕ Fin i) ⊕ (Unit ⊕ Fin i)

private def normal (n i : ℕ) : (WedgeAxis n i → ℝ) →ₗ[ℝ] ℝ := -LinearMap.proj (.inr none)

private def face (n i a p U : ℕ) : Face n i → (WedgeAxis n i → ℝ) →ₗ[ℝ] ℝ
  | .inl (.inl j) => -LinearMap.proj (.inl j)
  | .inl (.inr j) => -LinearMap.proj (.inr (some j))
  | .inr (.inl _) => (a:ℝ) • (∑ j : Fin n, LinearMap.proj (.inl j)) +
      (p*U : ℕ) • LinearMap.proj (.inr none)
  | .inr (.inr j) => LinearMap.proj (.inr (some j)) + (p:ℝ) • LinearMap.proj (.inr none)

private def bound (n i a U m : ℕ) : Face n i → ℝ
  | .inl _ => 0
  | .inr (.inl _) => (a*U*m:ℕ)
  | .inr (.inr _) => ((1+a)*m:ℕ)

private theorem free_iff (n i a p U m : ℕ) (x : WedgeAxis n i → ℝ) :
    x ∈ nonbaseRegion (face n i a p U) (bound n i a U m) ↔
      (∀ j, 0≤x (.inl j)) ∧ (∀ j, 0≤x (.inr (some j))) ∧
        (a:ℝ)*(∑ j, x (.inl j))+(p*U:ℕ)*x (.inr none) ≤ (a*U*m:ℕ) ∧
        ∀ j, x (.inr (some j))+(p:ℝ)*x (.inr none) ≤ ((1+a)*m:ℕ) := by
  change (∀ z, face n i a p U z x ≤ bound n i a U m z) ↔ _
  simp [Sum.forall,face,bound,LinearMap.sum_apply,and_assoc]

private theorem as_cap (n i a p U m : ℕ) :
    graftCap (normal n i) (nonbaseRegion (face n i a p U) (bound n i a U m)) 0 =
      wedgeBody n i a p U m := by
  ext x
  change (x ∈ nonbaseRegion _ _ ∧ -x (.inr none) ≤ 0) ↔ _
  rw [free_iff]
  change _ ↔ (∀ j, 0≤x j) ∧ _ ∧ _
  simp only [Sum.forall,Option.forall,neg_nonpos]
  tauto

private theorem as_base (n i a p U m : ℕ) :
    graftBase (normal n i) (nonbaseRegion (face n i a p U) (bound n i a U m)) 0 =
      wedgeBase n i a p U m := by
  ext x
  change (x ∈ nonbaseRegion _ _ ∧ -x (.inr none)=0) ↔ x ∈ wedgeBody _ _ _ _ _ _ ∧ _
  rw [← as_cap]
  change _ ↔ (x ∈ nonbaseRegion _ _ ∧ -x (.inr none)≤0) ∧ x (.inr none)=0
  simp only [neg_eq_zero,neg_nonpos]
  exact ⟨fun h => ⟨⟨h.1,h.2.ge⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩

/-- The nonbase inequalities have an integral common strict recession direction
with first horizontal coordinate 1 for every positive numerator a. Hence each
individual cap in the signed-count theorem can be fitted without any hypothesis
on U beyond positivity. -/
theorem prepare_wedge_graft_with_chart (n i a p U m : ℕ) (ha : 0<a) (hp : 2≤p) (hU : 0<U) (hm : 0<m) :
    ∃ (D : PreparedOrthantGraft (wedgeBody (n+1) i a p U m))
      (L : LatticeLinearEquiv (WedgeAxis (n+1) i)) (t : WedgeAxis (n+1) i → ℤ),
      L.place t '' wedgeBody (n+1) i a p U m = graftCap D.height D.freeRegion D.baseHeight ∧
      ∀ x, D.height (L.place t x) = D.baseHeight - x (.inr none) := by
  let J := WedgeAxis (n+1) i
  let S : ℤ := a*(n+1:ℕ)+1
  let z : J → ℤ := Sum.elim (fun _ => 1) (fun u => u.elim (-S) (fun _ => 1))
  have sp : (0:ℝ)<(S:ℝ) := by dsimp [S]; positivity
  have Pp : 0<p*U := Nat.mul_pos (by omega) hU
  have P1 : (1:ℝ)≤(p*U:ℕ) := by exact_mod_cast Pp
  have hh (f : Face (n+1) i) : face (n+1) i a p U f (castPoint z)<0 := by
    rcases f with (j|j) | (j|j)
    · simp [face,castPoint,z]
    · simp [face,castPoint,z]
    · have hP := mul_le_mul_of_nonneg_right P1 sp.le
      simp only [one_mul] at hP
      simp [face,castPoint,z,LinearMap.sum_apply]
      dsimp [S] at hP ⊢
      push_cast at hP ⊢
      nlinarith only [hP]
    · have pp : (2:ℝ)≤p := by exact_mod_cast hp
      have h := mul_le_mul_of_nonneg_right pp sp.le
      simp [face,castPoint,z]
      have hS : (1:ℝ)≤(S:ℝ) := by dsimp [S]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) n]
      nlinarith only [h,hS]
  rw [← as_cap]
  apply prepare_orthant_graft_with_chart (normal (n+1) i) _ _ (fun x => ⟨-x (.inr none),by simp [normal,castPoint]⟩)
    z (.inl 0) rfl hh (by simpa [normal,castPoint,z] using sp)
  · rw [as_cap]; exact wedgeBody_rational _ _ _ _ _ _ ha (by omega) hU hm
  · rw [as_base]; exact wedgeBase_integral _ _ _ _ _ _ ha hU hm
  · rw [as_cap]
    refine ⟨0,fun _ => le_rfl,?_,?_⟩
    · change (a:ℝ)*(∑ _ : Fin (n+1), (0:ℝ))+(p*U:ℕ)*0 ≤ (a*U*m:ℕ)
      simp; positivity
    · intro j; change (0:ℝ)+(p:ℝ)*0 ≤ ((1+a)*m:ℕ); simp; positivity

/-- Count-only projection, with the original signature. -/
theorem prepare_wedge_graft (n i a p U m : ℕ) (ha : 0<a) (hp : 2≤p) (hU : 0<U) (hm : 0<m) :
    Nonempty (PreparedOrthantGraft (wedgeBody (n+1) i a p U m)) := by
  obtain ⟨D, -, -, -, -⟩ := prepare_wedge_graft_with_chart n i a p U m ha hp hU hm
  exact ⟨D⟩

#print axioms prepare_wedge_graft_with_chart
#print axioms prepare_wedge_graft
end
end KiwiLean.Wave3_7
