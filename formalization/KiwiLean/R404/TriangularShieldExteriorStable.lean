import KiwiLean.R404.TriangularShieldJoinSelection

/-! R404 §8, the canonical event is stable under every modification
of concealed bits of the selected outermost circuits. The actual
selected circuits also all attach to zero by the visible joins. -/

noncomputable section

open Set Finset
open scoped ENNReal Classical BigOperators

namespace KiwiLean.R404.Triangular

namespace ShieldMode

theorem openIndex_eq_circuit_or_join {k : ℕ} {i : ShieldOpenIndex} (hi : i ∈ shieldOpenIndices k) :
    (∃ j : Fin k, i = (0,(j.val:ℤ)+1)) ∨
      ∃ j : Fin k, j.val+1 < k ∧ i = shieldJoinLabel j := by
  rcases Finset.mem_union.mp hi with h | h
  · obtain ⟨h0,hI⟩ := Finset.mem_product.mp h
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hI
    let j : Fin k := ⟨(i.2-1).toNat,by omega⟩
    exact .inl ⟨j,Prod.ext (Finset.mem_singleton.mp h0) (by dsimp [j]; omega)⟩
  · obtain ⟨h1,hI⟩ := Finset.mem_product.mp h
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hI
    let j : Fin k := ⟨(i.2-1).toNat,by omega⟩
    exact .inr ⟨j,by dsimp [j]; omega,
      Prod.ext (Finset.mem_singleton.mp h1) (by dsimp [j,shieldJoinLabel]; omega)⟩

theorem joinLabel_mem_openIndices {k : ℕ} (j : Fin k) (hj : j.val+1 < k) :
    shieldJoinLabel j ∈ shieldOpenIndices k :=
  Finset.mem_union.mpr (.inr (Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr rfl,
    Finset.mem_Icc.mpr ⟨by dsimp [shieldJoinLabel]; omega,by dsimp [shieldJoinLabel]; omega⟩⟩))

variable {k l : ℕ} (m : ShieldMode k l) {ω ω' : Config}

theorem shieldEvent_stable (hm : m.Selected ω) (hk : 0 < k) (hl : 0 < l)
    (hEnv : ∀ j : Fin k, AnnularCandidate.ExteriorEnvelope (shieldCenter l ((j.val:ℤ)+1)) l)
    (hω : ω ∈ canonicalShieldEvent k l)
    (hRead : EqOn ω ω' ((m.layout hl).visibleBox (shieldExtent k l))) :
    ω' ∈ canonicalShieldEvent k l := by
  have hm' := m.selected_stable hm hl hEnv hRead
  have hRoot : ω' ∈ (literalShieldRootTest l).event := by
    obtain ⟨c,hc,hW⟩ := m.root_exterior_walk hm hl hk (hEnv ⟨0,hk⟩) hω.1.1
    have H := (m.layout hl).exteriorWalk_transfer hRead
      ((shieldRootWindow_subset_central hk).trans ((shieldCentralWindow_subset_rectangle k l).trans
        (shieldRectangle_subset_extent k l))) hW
    exact literalShieldRootTest_iff.mpr ⟨m ⟨0,hk⟩,(AnnularCandidate.select_some_spec (hm' ⟨0,hk⟩)).1,c,hc,H⟩
  have hOpen : ∀ i ∈ shieldOpenIndices k, ω' ∈ (literalShieldOpenTest l i).event := by
    intro i hi
    have hωi := Set.mem_iInter.mp (Set.mem_iInter.mp hω.1.2 i) hi
    rcases openIndex_eq_circuit_or_join hi with ⟨j,rfl⟩ | ⟨j,hj,rfl⟩
    · rw [literalShieldOpenTest,ite_eq_left (show ((0,(j.val:ℤ)+1) : ShieldOpenIndex).1 = 0 from rfl)]
      exact ⟨m j,(AnnularCandidate.select_some_spec (hm' j)).1⟩
    · have hJ : (shieldJoinLabel j).1 ≠ 0 := by change (1:Fin 2) ≠ 0; decide
      obtain ⟨a,ha,b,hb,hW⟩ := m.join_exterior_walk hm hl hEnv j hj hωi
      have H := (m.layout hl).exteriorWalk_transfer hRead
        ((shieldOpenWindow_subset_central hi).trans ((shieldCentralWindow_subset_rectangle k l).trans
          (shieldRectangle_subset_extent k l))) hW
      exact (literalShieldOpenTest_join_iff hJ).mpr
        ⟨m j,m (shieldNext j hj),(AnnularCandidate.select_some_spec (hm' j)).1,
          (AnnularCandidate.select_some_spec (hm' (shieldNext j hj))).1,a,ha,b,hb,H⟩
  have hClosed : ∀ j ∈ shieldClosedIndices k, ω' ∈ (literalShieldClosedTest k l j).event := by
    intro j hj
    have hAgree : EqOn ω ω' (↑(literalShieldClosedTest k l j).sites : Set Site) := by
      intro z hz
      exact hRead (m.closedWindow_subset_visible hl hj ((canonicalLiteralShieldTests k l).closedSupport j hj hz))
    have hωj := Set.mem_iInter.mp (Set.mem_iInter.mp hω.2 j) hj
    exact ((literalShieldClosedTest k l j).reads hAgree).mp hωj
  exact ⟨⟨hRoot,Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr (hOpen i)⟩,
    Set.mem_iInter.mpr fun j => Set.mem_iInter.mpr (hClosed j)⟩

theorem allAttached_of_shieldEvent (hm : m.Selected ω) (hk : 0 < k) (hl : 0 < l)
    (hEnv : ∀ j : Fin k, AnnularCandidate.ExteriorEnvelope (shieldCenter l ((j.val:ℤ)+1)) l)
    (hω : ω ∈ canonicalShieldEvent k l) (j : Fin k) :
    ∃ c ∈ (m j).boundary, Walk ((m.layout hl).exteriorSites ω) 0 c := by
  have H (n : ℕ) (hn : n < k) :
      ∃ c ∈ (m ⟨n,hn⟩).boundary, Walk ((m.layout hl).exteriorSites ω) 0 c := by
    induction n with
    | zero =>
      obtain ⟨c,hc,hW⟩ := m.root_exterior_walk hm hl hk (hEnv ⟨0,hk⟩) hω.1.1
      exact ⟨c,hc,hW.mono Set.inter_subset_left⟩
    | succ n ih =>
      let i : Fin k := ⟨n,by omega⟩
      have hi : i.val+1 < k := hn
      obtain ⟨c,hc,hPrev⟩ := ih i.isLt
      have hLabel := joinLabel_mem_openIndices i hi
      have hωi := Set.mem_iInter.mp (Set.mem_iInter.mp hω.1.2 (shieldJoinLabel i)) hLabel
      obtain ⟨a,ha,b,hb,hAB⟩ := m.join_exterior_walk hm hl hEnv i hi hωi
      have hCA : Walk ((m.layout hl).exteriorSites ω) c a :=
        (m.layout hl).boundary_walk_exterior (m.boundariesOpen_of_selected hm hl) hc ha
      exact ⟨b,hb,(hPrev.trans hCA).trans (hAB.mono Set.inter_subset_left)⟩
  exact H j.val j.isLt

end ShieldMode

#print axioms ShieldMode.shieldEvent_stable
#print axioms ShieldMode.allAttached_of_shieldEvent

end KiwiLean.R404.Triangular

