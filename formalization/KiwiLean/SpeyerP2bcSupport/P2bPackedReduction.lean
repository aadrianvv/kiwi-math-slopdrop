module

public import KiwiLean.SpeyerP2bcSupport.P2bNoPacking
public import KiwiLean.SpeyerP2bcSupport.P2bCrowdComponents
public import KiwiLean.SpeyerP2bcSupport.P2bPenultimateReduction
public import KiwiLean.SpeyerP2bcSupport.P2cPolynomialBase

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate Matroid Polynomial Set
open scoped Classical BigOperators Polynomial

theorem nonempty_clean_rank_pos {E : Type*} [Finite E] (M : Matroid E)
    (hc : cleanGround M) (he : M.E.Nonempty) : 1≤M.eRank.toNat := by
  obtain ⟨e,he⟩ := he
  have H := M.eRk_le_eRank {e}
  rw [(hc e he).1.eRk_eq] at H
  exact ENat.toNat_le_toNat H (by rw [←eRk_ground]; exact finite_eRk _ _)

def PackedConnectedPenultimate (E : Type) [Finite E] : Prop :=
  ∀ M : Matroid E, CircuitConnected M → cleanGround M →
    2≤M.eRank.toNat → M.eRank.toNat≤M✶.eRank.toNat →
    (∃ B C, M.IsBase B ∧ M.IsBase C ∧ Disjoint B C) →
    0 ≤ (actualG M).coeff (M.eRank.toNat-1)

theorem no_packing_rank_penultimate_zero {E : Type} [Fintype E] (M : Matroid E)
    (hm : CircuitConnected M) (hc : cleanGround M) (he : M.E.Nonempty)
    (hr : 2≤M.eRank.toNat) (hb : M.eRank.toNat≤M✶.eRank.toNat)
    (hpack : ¬∃ B C, M.IsBase B ∧ M.IsBase C ∧ Disjoint B C) :
    (actualG M).coeff (M.eRank.toNat-1) = 0 := by
  have h2 := cleanGround_size_two hc he
  let n := M.E.ncard-2
  obtain ⟨f,hf,hF⟩ := ground_chart_exists M n (by dsimp [n]; omega)
  let N := M.comap f
  have hg := chart_ground M f hF
  have hnc := chart_clean M f hf hF hc
  have hconn := chart_circuit_connected M hm f hf hF
  have hrk := chart_rank M f hF
  have hp : ¬∃ B C, N.IsBase B ∧ N.IsBase C ∧ Disjoint B C := by
    rintro ⟨B,C,hB,hC,hd⟩
    have H (X : Set (Fin (n+2))) (hX : N.IsBase X) : M.IsBase (f '' X) := by
      have hh := hX.isBasis_ground
      change (M.comap f).IsBasis X (M.comap f).E at hh
      obtain ⟨h,_⟩ := comap_isBasis_iff.mp hh
      have ee : f '' (M.comap f).E=M.E := by rw [chart_ground M f hF,image_univ,hF]
      rwa [ee,isBasis_ground_iff] at h
    exact hpack ⟨_,_,H B hB,H C hC,hd.image hf.injOn (subset_univ _) (subset_univ _)⟩
  have hbal : 2*zRank N N.E ≤ (N.E.ncard:ℤ) := by
    have H := rank_corank_card_finite M
    have E : N.E.ncard=M.E.ncard := by rw [hg,←hF,←image_univ,ncard_image_of_injective _ hf]
    simp only [N,zRank,eRk_ground,hrk,E]
    omega
  have Z := actualG_penultimate_zero_of_no_packing N hg hconn (by rwa [hrk]) hbal hp
  have H : actualG N=actualG M := by
    have hne : N.E.Nonempty := by rw [hg]; exact univ_nonempty
    have hNsz : 1<N.E.ncard := by rw [hg]; simp
    rw [actualG_connected N hconn hne hNsz,actualG_connected M hm he (by omega),
      actualH_chart_eq M f hf hF hc]
  rwa [H,hrk] at Z

theorem rank_penultimate_of_packed_connected {E : Type} [Fintype E] (M : Matroid E)
    (H : PackedConnectedPenultimate E) (he : M.E.Nonempty) :
    0 ≤ (actualG M).coeff (M.eRank.toNat-1) := by
  induction hN : M.E.ncard using Nat.strong_induction_on generalizing M with
  | h n ih =>
    by_cases hc : cleanGround M
    · have hp := nonempty_clean_rank_pos M hc he
      by_cases h1 : M.eRank.toNat=1
      · simpa only [h1,Nat.sub_self] using le_of_eq (actualG_const_linear_nonempty M he).1.symm
      by_cases h₂ : M.eRank.toNat ≤ M✶.eRank.toNat
      · by_cases hm : CircuitConnected M
        · by_cases hpk : ∃ B C, M.IsBase B ∧ M.IsBase C ∧ Disjoint B C
          · exact H M hm hc (by omega) h₂ hpk
          · rw [no_packing_rank_penultimate_zero M hm hc he (by omega) h₂ hpk]
        · have nh : ¬RankIsConnected M := hm ∘ (rankConnected_iff_circuitConnected M).mp
          unfold RankIsConnected RankConnected at nh
          push Not at nh
          obtain ⟨A,B,h⟩ := nh
          let L := M ↾ A
          let R := M ↾ B
          have hgL : L.E=A := restrict_ground_eq
          have hgR : R.E=B := restrict_ground_eq
          have hA : A⊆M.E := h.2.2.2.1 ▸ subset_union_left
          have hB : B⊆M.E := h.2.2.2.1 ▸ subset_union_right
          have na : L.E.ncard<n := by
            rw [hgL,←hN]
            refine ncard_lt_ncard (hA.ssubset_of_ne ?_)
            intro e
            obtain ⟨x,hx⟩ := h.2.1
            exact (Set.disjoint_left.mp h.2.2.1) (e.symm ▸ hB hx) hx
          have nb : R.E.ncard<n := by
            rw [hgR,←hN]
            refine ncard_lt_ncard (hB.ssubset_of_ne ?_)
            intro e
            obtain ⟨x,hx⟩ := h.1
            exact (Set.disjoint_left.mp h.2.2.1) hx (e.symm ▸ hA hx)
          have hRank : L.eRank.toNat+R.eRank.toNat=M.eRank.toNat := by
            have hR := zRank_split_for_subset M h (show M.E⊆M.E from Subset.rfl)
            rw [inter_eq_right.mpr hA,inter_eq_right.mpr hB,←hgL,←hgR] at hR
            change zRank M M.E=zRank L L.E+zRank R R.E at hR
            simp only [zRank,eRk_ground] at hR
            omega
          have lne : L.E.Nonempty := hgL ▸ h.1
          have rne : R.E.Nonempty := hgR ▸ h.2.1
          have rl := nonempty_clean_rank_pos L (rankSplit_left_clean h hc) lne
          have rr := nonempty_clean_rank_pos R (rankSplit_left_clean (rankSplit_swap h) hc) rne
          rw [actualG_rankSplit h hc,←hRank,coeff_mul_sub_one_of_degree_bounds _ _ _ _ rl rr
            (natDegree_le_iff_coeff_eq_zero.mpr (fun k hk => actualG_coeff_zero_above_rank L hk))
            (natDegree_le_iff_coeff_eq_zero.mpr (fun k hk => actualG_coeff_zero_above_rank R hk))]
          exact add_nonneg (mul_nonneg (ih _ na L lne rfl) (rankTop_nonneg R))
            (mul_nonneg (rankTop_nonneg L) (ih _ nb R rne rfl))
      · by_cases eq : M.eRank.toNat-1 = M✶.eRank.toNat
        · rw [eq,←actualG_dual_for_penultimate M]
          exact rankTop_nonneg M✶
        · rw [actualG_coeff_zero_above_corank M (by omega)]
    · simp [actualG,he.ne_empty,hc]

theorem actualG_penultimate_of_packed_connected {E : Type} [Fintype E] (M : Matroid E)
    (H : PackedConnectedPenultimate E) (hd : 2≤nominalDegree M) :
    0 ≤ (actualG M).coeff (nominalDegree M-1) := by
  apply nominal_penultimate_of_rank_orientation
  · intro N _ hN
    apply rank_penultimate_of_packed_connected N H
    by_contra! h
    simp [eRank_def,h] at hN
  · exact hd

#print axioms actualG_penultimate_of_packed_connected
end KiwiLean.Speyer.Structure.Cells
