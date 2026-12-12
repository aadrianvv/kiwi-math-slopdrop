module

public import KiwiLean.R052.Geometry

@[expose] public section

/-! R052. Valtr's large-hole conjecture in even dimensions.
An alternative proof by induction on the growth exponent of ambient hull counts. -/

open Finset Module
open scoped Classical
namespace KiwiLean.R052

/-- Valtr’s conclusion holds in every dimension at least three. -/
theorem large_holes (V : Type*) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (hd : 3 ≤ finrank ℝ V) (k n : ℕ) :
    ∃ N : ℕ, ∀ P : Finset V, N ≤ P.card →
      (∀ T ⊆ P, T.card ≤ finrank ℝ V + 1 → AffineIndependent ℝ (fun x : T => x.val)) →
      (∀ T ⊆ P, T.card = finrank ℝ V + 1 →
        ((P.filter fun x => x ∉ T ∧ x ∈ convexHull ℝ (T : Set V))).card ≤ k) →
      ∃ S ⊆ P, S.card = n ∧ ConvexIndependent ℝ (fun x : S => x.val) ∧
        (P : Set V) ∩ convexHull ℝ (S : Set V) = (S : Set V) := by
  obtain ⟨N,hN⟩ := abstract_holes V (finrank ℝ V + 1) n (k + (finrank ℝ V + 1)) (by omega)
  refine ⟨N,fun P hp gp hk => ?_⟩
  have cap (T : Finset V) (tp : T ⊆ P) (tc : T.card = finrank ℝ V + 1) :
      ((ambient P).cl T).card ≤ k + (finrank ℝ V + 1) := by
    have eq : (ambient P).cl T \ T = P.filter (fun x => x ∉ T ∧ x ∈ convexHull ℝ (T : Set V)) := by
      ext x
      simp only [mem_sdiff,mem_cl,mem_filter]
      tauto
    rw [← card_sdiff_add_card_eq_card ((ambient P).ext tp),eq,tc]
    exact Nat.add_le_add_right (hk T tp tc) _
  obtain ⟨S,sp,sc,empty⟩ :=
    hN P hp (ambient P) (pencil_ambient P gp) (split_ambient P) cap
  refine ⟨S,sp,sc,?_,?_⟩
  · apply (convexIndependent_set_iff_notMem_convexHull_sdiff (s := (S : Set V))).mpr
    intro x hx hm
    have h : x ∈ (ambient P).cl (S.erase x) :=
      mem_cl.mpr ⟨sp hx,by rwa [coe_erase]⟩
    exact notMem_erase x S (empty _ (erase_subset ..) h)
  · ext x
    exact ⟨fun h => empty _ Subset.rfl (mem_cl.mpr h),fun h => ⟨sp h,subset_convexHull ℝ _ h⟩⟩

/-- The precise R052 statement for d = 2m ≥ 4. -/
theorem valtr_even (m k n : ℕ) (hm : 2 ≤ m) :
    ∃ N : ℕ, ∀ P : Finset (Fin (2*m) → ℝ), N ≤ P.card →
      (∀ T ⊆ P, T.card ≤ 2*m+1 → AffineIndependent ℝ (fun x : T => x.val)) →
      (∀ T ⊆ P, T.card = 2*m+1 →
        ((P.filter fun x => x ∉ T ∧ x ∈ convexHull ℝ (T : Set (Fin (2*m) → ℝ)))).card ≤ k) →
      ∃ S ⊆ P, S.card = n ∧ ConvexIndependent ℝ (fun x : S => x.val) ∧
        (P : Set (Fin (2*m) → ℝ)) ∩ convexHull ℝ (S : Set (Fin (2*m) → ℝ)) =
          (S : Set (Fin (2*m) → ℝ)) := by
  have h := large_holes (Fin (2*m) → ℝ) (by rw [finrank_pi, Fintype.card_fin]; omega) k n
  simp only [finrank_pi, Fintype.card_fin] at h
  obtain ⟨N,hN⟩ := h
  refine ⟨N,fun P hp gp hk => hN P hp gp (fun T ht he => ?_)⟩
  convert hk T ht he using 2
  congr 1
#print axioms large_holes
#print axioms valtr_even
end KiwiLean.R052
