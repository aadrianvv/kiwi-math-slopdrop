module

public import KiwiLean.SpeyerP2bcSupport.P2bChartDeficientClose
public import KiwiLean.SpeyerP2aFullSupport.SpeyerComponentReduction
public import KiwiLean.SpeyerP2aFullSupport.SpeyerPivotHIdentity

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate KiwiLean.Speyer.Structure Matroid Set Polynomial
open scoped Classical BigOperators

/-- The remaining connected exterior-positivity input, at one explicit
positive torus chart. This is a hypothesis, not a local axiom. -/
def ConnectedExteriorSign : Prop :=
  ∀ (n : ℕ) (M : Matroid (Fin (n+2))) (hg : M.E=univ),
    CircuitConnected M → cleanGround M →
    let T := standardCharacters (n+2)
    let r := M.eRank.toNat
    let c := M✶.eRank.toNat
    0 ≤ (-1:ℝ)^(r+c+1)*(((diagonalExteriorSum T (standardCharacters_injective _) M hg).coeff c).coeff r)

theorem rankTop_fin_from_exterior (hs : ConnectedExteriorSign) {n : ℕ}
    (M : Matroid (Fin (n+2))) (hg : M.E=univ) (hm : CircuitConnected M) (hc : cleanGround M) :
    0 ≤ rankTop M := by
  let T := standardCharacters (n+2)
  let r := M.eRank.toNat
  let c := M✶.eRank.toNat
  have H := hs n M hg hm hc
  change 0 ≤ (-1:ℝ)^(r+c+1)*(((diagonalExteriorSum T (standardCharacters_injective _) M hg).coeff c).coeff r) at H
  rw [rankTop_diagonalExterior M hg hm hc T (standardCharacters_injective _),←mul_assoc,←mul_assoc,
    ←mul_pow] at H
  have E₀ : (-1:ℝ)*(-1:ℝ)=1 := by norm_num
  rw [E₀,one_pow,one_mul] at H
  have HR : 0 < ∏ x,(T x : ℝ) := Finset.prod_pos fun i _=>by change (0:ℝ)<(i.val:ℝ)+1; positivity
  exact nonneg_of_mul_nonneg_right H HR

theorem connectedExteriorSign_verified : ConnectedExteriorSign := by
  intro n M hg hm hc
  exact actual_connected_exterior_sign M hg hm hc (standardCharacters (n+2))
    (standardCharacters_injective _) (fun i=>by change (0:ℝ)<(i.val:ℝ)+1; positivity)

theorem chart_circuit_connected {E : Type*} [Finite E] (M : Matroid E) (hm : CircuitConnected M)
    {n : ℕ} (f : Fin n→E) (hf : Function.Injective f) (hF : Set.range f=M.E) :
    CircuitConnected (M.comap f) := by
  have H := (rankConnected_iff_circuitConnected M).mpr hm
  apply (rankConnected_iff_circuitConnected (M.comap f)).mp
  intro A B Q
  apply H (f '' A) (f '' B)
  refine ⟨Q.1.image f,Q.2.1.image f,Q.2.2.1.image (hf.injOn : Set.InjOn f Set.univ) (Set.subset_univ _) (Set.subset_univ _),?_,?_⟩
  · rw [←Set.image_union,Q.2.2.2.1,chart_ground M f hF,Set.image_univ,hF]
  · have K (S : Set (Fin n)) : zRank M (f '' S)=zRank (M.comap f) S := by simp [zRank]
    rw [K,K,←hF,←Set.image_univ,K,←chart_ground M f hF]
    exact Q.2.2.2.2

theorem actualH_chart_eq {E : Type*} [Finite E] (M : Matroid E) {n : ℕ}
    (f : Fin (n+2)→E) (hf : Function.Injective f) (hF : Set.range f=M.E) (hc : cleanGround M) :
    actualH (M.comap f)=actualH M := by
  let T := standardCharacters (n+2)
  apply pvToBi_injective
  rw [←axisBi_eq_actualH (by omega) _ (chart_ground M f hF) (chart_clean M f hf hF hc)
    T (standardCharacters_injective _)]
  exact axisBi_eq_actualH_chart (by omega) M f hf hF hc T (standardCharacters_injective _)

theorem rankTop_chart_connected {E : Type*} [Finite E] (M : Matroid E)
    {n : ℕ} (f : Fin (n+2)→E) (hf : Function.Injective f) (hF : Set.range f=M.E)
    (hc : cleanGround M) (hm : CircuitConnected M) :
    rankTop (M.comap f)=rankTop M := by
  have H := chart_ground M f hF
  have k : (M.comap f).E.Nonempty := by rw [H]; exact univ_nonempty
  have e : M.E.Nonempty := hF ▸ Set.range_nonempty _
  rw [rankTop,rankTop,actualG,actualG,ite_eq_right k.ne_empty,ite_eq_right e.ne_empty,
    ite_eq_left (chart_clean M f hf hF hc),ite_eq_left hc,chart_rank M f hF,
    connected_component_count_one M hm e,
    connected_component_count_one _ (chart_circuit_connected M hm f hf hF) k,
    actualH_chart_eq M f hf hF hc]

theorem actualG_coeff_zero_above_rank {E : Type*} [Finite E] (M : Matroid E)
    {j : ℕ} (h : M.eRank.toNat<j) : (actualG M).coeff j=0 := by
  by_cases e : M.E.Nonempty
  · by_cases hc : cleanGround M
    · have h2 := cleanGround_size_two hc e
      let n := M.E.ncard-2
      obtain ⟨f,hf,hF⟩ := ground_chart_exists M n (by dsimp [n]; omega)
      have hd := actualH_degree_le_rank (M.comap f) (chart_ground M f hF)
        (chart_clean M f hf hF hc) (standardCharacters _) (standardCharacters_injective _)
      rw [actualH_chart_eq M f hf hF hc,chart_rank M f hF] at hd
      rw [actualG,ite_eq_right e.ne_empty,ite_eq_left hc,gFromH_coeff,
        coeff_eq_zero_of_natDegree_lt (hd.trans_lt h),mul_zero]
    · simp [actualG,e.ne_empty,hc]
  · have q : j≠0 := by omega
    rw [actualG,ite_eq_left (not_nonempty_iff_eq_empty.mp e),coeff_one,ite_eq_right q]

variable {E : Type} [Fintype E]

theorem rankTop_connected_from_exterior (M : Matroid E) (hs : ConnectedExteriorSign)
    (hm : CircuitConnected M) (hc : cleanGround M) (he : M.E.Nonempty) : 0 ≤ rankTop M := by
  have h2 := cleanGround_size_two hc he
  let n := M.E.ncard-2
  obtain ⟨f,hf,hF⟩ := ground_chart_exists M n (by dsimp [n]; omega)
  rw [←rankTop_chart_connected M f hf hF hc hm]
  exact rankTop_fin_from_exterior hs _ (chart_ground M f hF) (chart_circuit_connected M hm f hf hF)
    (chart_clean M f hf hF hc)

theorem rankTop_nonneg_from_exterior (M : Matroid E) (hs : ConnectedExteriorSign) :
    0 ≤ rankTop M := by
  induction hk : M.E.ncard using Nat.strong_induction_on generalizing M with
  | h n ih =>
    by_cases he : M.E.Nonempty
    · by_cases hc : cleanGround M
      · by_cases hM : CircuitConnected M
        · exact rankTop_connected_from_exterior M hs hM hc he
        · have H : ¬RankIsConnected M := hM ∘ (rankConnected_iff_circuitConnected M).mp
          unfold RankIsConnected RankConnected at H
          push Not at H
          obtain ⟨A,B,h⟩ := H
          let L := M ↾ A
          let R := M ↾ B
          have ha : A⊆M.E := h.2.2.2.1 ▸ subset_union_left
          have hb : B⊆M.E := h.2.2.2.1 ▸ subset_union_right
          have na : L.E.ncard<n := by
            rw [show L.E=A from restrict_ground_eq,←hk]
            apply ncard_lt_ncard (ht:=Set.toFinite _)
            refine ha.ssubset_of_ne ?_
            intro eq
            obtain ⟨x,hx⟩ := h.2.1
            exact (Set.disjoint_left.mp h.2.2.1) (eq.symm ▸ hb hx) hx
          have nb : R.E.ncard<n := by
            rw [show R.E=B from restrict_ground_eq,←hk]
            apply ncard_lt_ncard (ht:=Set.toFinite _)
            refine hb.ssubset_of_ne ?_
            intro eq
            obtain ⟨x,hx⟩ := h.1
            exact (Set.disjoint_left.mp h.2.2.1) hx (eq.symm ▸ ha hx)
          have r : L.eRank.toNat+R.eRank.toNat=M.eRank.toNat := by
            have hh := h.2.2.2.2
            have qL : zRank L L.E=zRank M A := by unfold L zRank; rw [restrict_ground_eq,restrict_eRk_eq _ Subset.rfl]
            have qR : zRank R R.E=zRank M B := by unfold R zRank; rw [restrict_ground_eq,restrict_eRk_eq _ Subset.rfl]
            rw [←qL,←qR] at hh
            unfold zRank at hh
            simp only [eRk_ground] at hh
            omega
          have hl := ih L.E.ncard na L rfl
          have hR := ih R.E.ncard nb R rfl
          rw [rankTop,actualG_rankSplit h hc,←r]
          change 0 ≤ (actualG L*actualG R).coeff (L.eRank.toNat+R.eRank.toNat)
          rw [coeff_mul_add_eq_of_natDegree_le (natDegree_le_iff_coeff_eq_zero.mpr
            (fun _ hi=>actualG_coeff_zero_above_rank L hi)) (natDegree_le_iff_coeff_eq_zero.mpr
            (fun _ hi=>actualG_coeff_zero_above_rank R hi))]
          exact mul_nonneg hl hR
      · rw [rankTop,actualG,ite_eq_right he.ne_empty,ite_eq_right hc]
        simp
    · have h := not_nonempty_iff_eq_empty.mp he
      rw [rankTop,actualG,ite_eq_left h]
      rw [Polynomial.coeff_one]; split <;> norm_num



theorem rankTop_nonneg (M : Matroid E) : 0 ≤ rankTop M :=
  rankTop_nonneg_from_exterior M connectedExteriorSign_verified

#print axioms rankTop_nonneg
end KiwiLean.Speyer.Structure.Cells
