module

public import KiwiLean.SpeyerP2bcSupport.P2cCubicConnectedStep
public import KiwiLean.SpeyerP2bcSupport.P2cRankSixStructural
public import KiwiLean.SpeyerP2bcSupport.P2bRankDual
public import KiwiLean.SpeyerP2bcSupport.P2cRankFiveClose

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate KiwiLean.Speyer Matroid Polynomial Set
open scoped BigOperators Classical Polynomial

variable {E : Type} [Fintype E]

def LowRankStructureThrough (E : Type) [Fintype E] (cap : ℕ) : Prop :=
  ∀ M : Matroid E, CircuitConnected M → cleanGround M →
    5 ≤ M.eRank.toNat → M.eRank.toNat ≤ cap → 5 ≤ nominalDegree M →
    (∃ (A B : Matroid E), A.E.Nonempty ∧ B.E.Nonempty ∧
      A.E.ncard < M.E.ncard ∧ B.E.ncard < M.E.ncard ∧
      A.eRank.toNat ≤ M.eRank.toNat ∧ B.eRank.toNat ≤ M.eRank.toNat ∧
      actualG A * actualG B = X * actualG M) ∨
    (∃ e∈M.E, CircuitConnected (M ＼ {e}) ∧ CircuitConnected (M ／ {e}) ∧
      ∃ C, (M ＼ {e}).IsCircuit C ∧ (M ／ {e}).Spanning C)

theorem actualG_cubic_of_rank_cap {cap : ℕ} (M : Matroid E)
    (hpen : ∀ N : Matroid E, 2≤nominalDegree N → 0 ≤ (actualG N).coeff (nominalDegree N-1))
    (hstr : LowRankStructureThrough E cap) (hr : M.eRank.toNat≤ cap) : 0 ≤ (actualG M).coeff 3 := by
  induction hk : M.E.ncard using Nat.strong_induction_on generalizing M with
  | h n ih =>
    by_cases hdegree : nominalDegree M≤4
    · by_cases lo : nominalDegree M<3
      · rw [actualG_coeff_zero_above_nominal M lo]
      have H : nominalDegree M=3 ∨ nominalDegree M=4 := by omega
      rcases H with h3|h4
      · unfold nominalDegree at h3
        by_cases H : M.eRank.toNat ≤ M✶.eRank.toNat
        · rw [min_eq_left H] at h3
          simpa only [rankTop,h3] using rankTop_nonneg M
        · rw [min_eq_right (le_of_not_ge H)] at h3
          simpa only [rankTop,h3,actualG_dual_for_penultimate] using rankTop_nonneg M✶
      · simpa only [h4] using hpen M (by omega)
    by_cases he : M.E.Nonempty
    · by_cases hc : cleanGround M
      · by_cases hM : CircuitConnected M
        · have hr5 : 5 ≤ M.eRank.toNat := by have H := min_le_left M.eRank.toNat M✶.eRank.toNat; change nominalDegree M≤ M.eRank.toNat at H; omega
          rcases hstr M hM hc hr5 hr (by omega) with ⟨A,B,hA,hB,ha,hb,hRa,hRb,hG⟩ |
            ⟨e,heE,hD,hK,C,hC,hS⟩
          · have hga := actualG_const_linear_nonempty A hA
            have hgb := actualG_const_linear_nonempty B hB
            have a := ih A.E.ncard (hk ▸ ha) A (hRa.trans hr) rfl
            have b := ih B.E.ncard (hk ▸ hb) B (hRb.trans hr) rfl
            have G := congrArg (fun p : ℝ[X] => p.coeff 4) hG
            rw [(cubic_product_arithmetic _ _ hga.1 hgb.1).2,coeff_X_mul] at G
            rw [←G]
            exact add_nonneg (add_nonneg (mul_nonneg hga.2 b)
              (mul_nonneg ((speyer_p2a_quadratic E).1 A) ((speyer_p2a_quadratic E).1 B)))
              (mul_nonneg a hgb.2)
          · have hsz : 2<M.E.ncard := by
              have H := ENat.toNat_le_toNat (M.eRk_le_encard M.E) (finite_encard _)
              rw [eRk_ground,←Set.ncard] at H
              omega
            have hm := actual_cubic_connected_step_of_spanning_circuit M hM hsz heE hD hK (by omega) hC hS
            have a : (M ＼ {e}).E.ncard < n := by
              rw [delete_ground,Set.ncard_sdiff_singleton_of_mem heE,←hk]
              omega
            have b : (M ／ {e}).E.ncard< n := by simpa only [delete_ground,contract_ground] using a
            have ranks := true_minor_ranks M (hc e heE).1 (hc e heE).2
            change (M ＼ {e}).eRank.toNat = M.eRank.toNat ∧
              (M ／ {e}).eRank.toNat+1=M.eRank.toNat at ranks
            have pa := ih _ a (M ＼ {e}) (by omega) rfl
            have pb := ih _ b (M ／ {e}) (by omega) rfl
            linarith
        · have H : ¬RankIsConnected M := hM ∘ (rankConnected_iff_circuitConnected M).mp
          unfold RankIsConnected RankConnected at H
          push Not at H
          obtain ⟨A,B,h⟩ := H
          let L := M ↾ A
          let R := M ↾ B
          have ha : A⊆M.E := h.2.2.2.1 ▸ subset_union_left
          have hb : B⊆M.E := h.2.2.2.1 ▸ subset_union_right
          have hga := actualG_const_linear_nonempty L h.1
          have hgb := actualG_const_linear_nonempty R h.2.1
          rw [actualG_rankSplit h hc,(cubic_product_arithmetic _ _ hga.1 hgb.1).1]
          exact add_nonneg (mul_nonneg hga.2 ((speyer_p2a_quadratic E).1 R))
            (mul_nonneg ((speyer_p2a_quadratic E).1 L) hgb.2)
      · simp [actualG,he.ne_empty,hc]
    · have h := not_nonempty_iff_eq_empty.mp he
      simp [actualG,h,Polynomial.coeff_one]

theorem actualG_cubic_of_nominal_cap {cap : ℕ} (M : Matroid E)
    (hpen : ∀ N : Matroid E, 2≤nominalDegree N → 0 ≤ (actualG N).coeff (nominalDegree N-1))
    (hstr : LowRankStructureThrough E cap) (hd : nominalDegree M≤ cap) : 0 ≤ (actualG M).coeff 3 := by
  unfold nominalDegree at hd
  by_cases h : M.eRank.toNat≤ M✶.eRank.toNat
  · rw [min_eq_left h] at hd
    exact actualG_cubic_of_rank_cap M hpen hstr hd
  · rw [min_eq_right (le_of_not_ge h)] at hd
    rw [←actualG_dual_for_penultimate M]
    exact actualG_cubic_of_rank_cap M✶ hpen hstr hd

theorem actualG_nonnegative_through_five_with_structure (M : Matroid E)
    (hpen : ∀ N : Matroid E, 2≤nominalDegree N → 0 ≤ (actualG N).coeff (nominalDegree N-1))
    (hstr : LowRankStructureThrough E 5) (hd : nominalDegree M ≤ 5) (k : ℕ) :
    0 ≤ (actualG M).coeff k := by
  by_cases h : M.E.Nonempty
  · have H := actualG_const_linear_nonempty M h
    by_cases hₖ : k≤ nominalDegree M
    · have hsmall : k≤5 := hₖ.trans hd
      interval_cases k
      · simp [H.1]
      · exact H.2
      · exact (speyer_p2a_quadratic E).1 M
      · exact actualG_cubic_of_nominal_cap M hpen hstr hd
      · by_cases eq : nominalDegree M=5
        · simpa only [eq] using hpen M (by omega)
        · have eq' : nominalDegree M=4 := by omega
          have ht : 0 ≤ (actualG M).coeff (nominalDegree M) := by
            unfold nominalDegree
            by_cases H : M.eRank.toNat ≤ M✶.eRank.toNat
            · simpa only [min_eq_left H,rankTop] using rankTop_nonneg M
            · simpa only [min_eq_right (le_of_not_ge H),rankTop,actualG_dual_for_penultimate] using rankTop_nonneg M✶
          simpa only [eq'] using ht
      · have eq : nominalDegree M=5 := by omega
        have ht : 0 ≤ (actualG M).coeff (nominalDegree M) := by
          unfold nominalDegree
          by_cases H : M.eRank.toNat ≤ M✶.eRank.toNat
          · simpa only [min_eq_left H,rankTop] using rankTop_nonneg M
          · simpa only [min_eq_right (le_of_not_ge H),rankTop,actualG_dual_for_penultimate] using rankTop_nonneg M✶
        simpa only [eq] using ht
    · rw [actualG_coeff_zero_above_nominal M (by omega)]
  · have he := not_nonempty_iff_eq_empty.mp h
    rw [actualG,ite_eq_left he,Polynomial.coeff_one]
    split <;> norm_num

theorem low_rank_structure_through_six : LowRankStructureThrough E 6 := by
  intro M hm hc hl hu hd
  have h5 : RankFiveLongCircuitOrTiplessSpike E := by
    intro N hN hSep hR hD
    have H := rank_corank_ground_card N
    exact Or.inl (rank_five_long_circuit N hN hSep (by omega) (by omega))
  exact lowRankStructure_of_circumference
    (lowRankCircumference_of_exact_gates h5 (rank_six_long_circuit_pure (E:=E)))
    M hm hc hl hu hd

theorem low_rank_structure_through_five : LowRankStructureThrough E 5 := by
  intro M hm hc hl hu hd
  by_cases H : ∃ A B, ProperTwoSeparation M A B
  · obtain ⟨A,B,h⟩ := H
    exact Or.inl (actualG_proper_twoSep_induction M h hm hc)
  push Not at H
  have hs : 10≤ M.E.ncard := by
    have hr := rank_corank_ground_card M
    have hk : 5≤ M✶.eRank.toNat := hd.trans (min_le_right _ _)
    omega
  obtain ⟨C,hC,hCr⟩ := rank_five_long_circuit M hm H (by omega) hl
  have hCne : C≠M.E := by
    intro q
    have H := circuit_zRank_add_one hC
    rw [q,zRank,eRk_ground,KiwiLean.Speyer.Structure.Penultimate.zCard_ncard] at H
    omega
  obtain ⟨e,he,hdel,hspan⟩ := long_circuit_selects_cubic_pivot M hC hCne (hCr.trans' hu)
  obtain ⟨hD,hK⟩ := clean_three_connected_minors M hm (by omega) H he
  exact Or.inr ⟨e,he,hD,hK,C,hdel,hspan⟩

theorem actualG_p2c_of_penultimate (M : Matroid E)
    (hpen : ∀ N : Matroid E, 2≤nominalDegree N → 0 ≤ (actualG N).coeff (nominalDegree N-1)) :
    (nominalDegree M≤5 → ∀ k,0 ≤ (actualG M).coeff k) ∧
      (nominalDegree M≤6 → 0 ≤ (actualG M).coeff 3) :=
  ⟨actualG_nonnegative_through_five_with_structure M hpen low_rank_structure_through_five,
   actualG_cubic_of_nominal_cap M hpen low_rank_structure_through_six⟩

#print axioms actualG_p2c_of_penultimate
end KiwiLean.Speyer.Structure.Cells
