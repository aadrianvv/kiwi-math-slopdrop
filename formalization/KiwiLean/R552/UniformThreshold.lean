import KiwiLean.R552.UniformCases

/-!
# Reduction to the initial inequality and the growing-defect transfer

The resulting threshold is a single absolute natural number. Neither
the reference block count nor the regular degree is fixed in advance.
-/

set_option autoImplicit false
noncomputable section
namespace KiwiLean.R552

theorem upper_matching_of_inputs (hI : InitialRange) (hT : GrowingTransfer) :
    ∃ N : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      {q d k : ℕ}, 0 < d → Fintype.card V = 2*q*d → N ≤ Fintype.card V →
      G.IsRegularOfDegree d → k ≤ q*d →
      matchingCount G k ≤ matchingCount (blockGraph q d) k ∧
        (4 ≤ k → (matchingCount G k = matchingCount (blockGraph q d) k ↔
          IsBlockUnion G q d)) := by
  classical
  obtain ⟨N,hN⟩ := Threshold.Exception.bounded_order hT
  refine ⟨max N 48, ?_⟩
  intro V _ G _ q d k hd hn hsize hr hk
  have hn' := hsize.trans_eq hn
  have hord : 48 ≤ 2*(q*d) := by simpa only [mul_assoc] using (le_max_right N 48).trans hn'
  have hq : 0 < q := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,zero_mul,mul_zero] at hord
    omega
  by_cases hb : IsBlockUnion G q d
  · have he := matchingCount_iso hb.some k
    exact ⟨he.le, fun _ => iff_of_true he hb⟩
  have hd' : 2 ≤ d := by
    by_contra! h
    have hu : d = 1 := by omega
    subst d
    exact hb (isBlockUnion_of_balancedBlocks hd hn
      (KiwiLean.R549.balancedBlocks_of_degree_one hr))
  let e : BlockVertices q d ≃ V :=
    Fintype.equivOfCardEq ((Window.reference_size q d).trans hn.symm)
  let H := G.comap e
  have he : H ≃g G := SimpleGraph.Iso.comap e G
  let _ : DecidableRel H.Adj := Classical.decRel _
  have hr' : H.IsRegularOfDegree d := by
    intro v
    exact (he.degree_eq v).symm.trans (hr.degree_eq _)
  have hg : ¬ IsBlockUnion H q d := fun ⟨f⟩ => hb ⟨he.symm.trans f⟩
  rw [← matchingCount_iso he]
  by_cases hi : 12*(k-1) ≤ q*d
  · obtain ⟨hu,heq⟩ := hI H hq hd' hr' hi
    exact ⟨hu, fun h => ⟨fun h' => (hg (heq h h')).elim,fun h' => (hb h').elim⟩⟩
  have hu : matchingCount H k < matchingCount (blockGraph q d) k := by
    by_contra! hv
    let x : Threshold.Exception := ⟨q,d,k,q*d-k,H,hq,hd',by omega,by omega,by omega,hr',hg,hv⟩
    exact not_lt.mpr ((le_max_left N 48).trans hn') (hN x)
  exact ⟨hu.le, fun _ => iff_of_false hu.ne hb⟩

#print axioms upper_matching_of_inputs
end KiwiLean.R552
