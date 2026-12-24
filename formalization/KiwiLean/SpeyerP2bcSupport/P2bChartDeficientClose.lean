module

public import KiwiLean.SpeyerP2bcSupport.P2bChartDeficientFactor

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate KiwiLean.Speyer.Structure Set Matroid Polynomial
open scoped Classical BigOperators

theorem chartTag_true_count {n : ℕ} (T S : Finset (Fin n)) :
    chartColorCount true (S.map (chartTagEmbedding T))=(S∩T).card := by
  have K : (S.map (chartTagEmbedding T)).filter (fun a=>a.1=true) =
      (S∩T).map (chartTagEmbedding T) := by
    ext x; constructor
    · intro h
      obtain ⟨hm,hc⟩ := Finset.mem_filter.mp h
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hm
      exact Finset.mem_map.mpr ⟨i,Finset.mem_inter.mpr ⟨hi,by
        change decide (i∈T)=true at hc
        exact of_decide_eq_true hc⟩,rfl⟩
    · intro h
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp h
      obtain ⟨hs,ht⟩ := Finset.mem_inter.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨i,hs,rfl⟩,by
        change decide (i∈T)=true
        simp [ht]⟩
  rw [chartColorCount,K,Finset.card_map]

theorem stable_transversal_zero_deficient {n : ℕ} (M : Matroid (Fin (n+2))) (hg : M.E=univ)
    (hconn : CircuitConnected M) (hnl : ∀ i,M.IsNonloop i)
    (w₁ w₂ : Fin (n+2)→ℝ) (hgen : LinearIndependent ℚ (fun i=>w₁ i-w₂ i))
    (hD : let D := diagonalDilworth M (fun i _=>hnl i)
      zRank D M.E<2*zRank M M.E-1)
    (T : Finset (Fin (n+2))) (ht : T.card=M.eRank.toNat) :
    stableMixedEuler M w₁ w₂ ∅ (Finset.univ.map (chartTagEmbedding T))=0 := by
  let D := diagonalDilworth M (fun i _=>hnl i)
  have he : M.E.Nonempty := by rw [hg]; exact univ_nonempty
  have K : ¬RankIsConnected D := diagonal_not_connected_of_rank_deficiency M _ he hD
  unfold RankIsConnected RankConnected at K
  push Not at K
  obtain ⟨A,B,h⟩ := K
  let U := (Set.toFinite A).toFinset
  let V := (Set.toFinite B).toFinset
  have ha : (↑U : Set (Fin (n+2)))=A := Set.Finite.coe_toFinset _
  have hb : (↑V : Set (Fin (n+2)))=B := Set.Finite.coe_toFinset _
  have Dg : D.E=M.E := rfl
  have Q : U∪V=Finset.univ := by
    apply Finset.coe_injective
    rw [Finset.coe_union,ha,hb,h.2.2.2.1,Dg,hg,Finset.coe_univ]
  have Hd : RankSplit (zRank D) D.E (U : Set (Fin (n+2))) (V : Set (Fin (n+2))) := by simpa only [ha,hb] using h
  have J := chart_split_stable M hg w₁ w₂ hnl hgen U V T Hd
  rw [Q] at J
  have Aux : zRank M A + zRank M B > zRank M M.E := by
    have H := zRank_submod M A B
    rw [disjoint_iff_inter_eq_empty.mp h.2.2.1,h.2.2.2.1,Dg] at H
    have z : zRank M ∅=0 := by simp [zRank]
    rw [z,zero_add] at H
    refine lt_of_le_of_ne H ?_
    intro eq
    exact (rankConnected_iff_circuitConnected M).mpr hconn A B
      ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1.trans Dg,eq.symm⟩
  have eqU : (U∩T)∪(V∩T)=T := by rw [←Finset.union_inter_distrib_right,Q,Finset.univ_inter]
  have hd : Disjoint (U∩T) (V∩T) := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hj
    have hu : i∈(U : Set (Fin (n+2))) := (Finset.mem_inter.mp hi).1
    have hv : i∈(V : Set (Fin (n+2))) := (Finset.mem_inter.mp hj).1
    rw [ha] at hu
    rw [hb] at hv
    exact Set.disjoint_left.mp h.2.2.1 hu hv
  have C := Finset.card_union_of_disjoint hd
  rw [eqU,ht] at C
  have hRank : zRank M M.E=(M.eRank.toNat : ℤ) := by simp [zRank,eRk_ground]
  rw [hRank,←ha,←hb] at Aux
  have f : (((U∩T).card : ℤ)<zRank M (U : Set (Fin (n+2)))) ∨
      (((V∩T).card : ℤ)<zRank M (V : Set (Fin (n+2)))) := by omega
  rw [J]
  rcases f with f|f
  · rw [chart_stable_zero_insufficient_true M w₁ w₂ U T f,zero_mul]
  · rw [chart_stable_zero_insufficient_true M w₁ w₂ V T f,mul_zero]

theorem actual_connected_exterior_sign {n : ℕ} (M : Matroid (Fin (n+2))) (hg : M.E=univ)
    (hconn : CircuitConnected M) (hc : cleanGround M)
    (T : Fin (n+2)→ℝˣ) (ht : Function.Injective T) (hT : ∀ i, 0<(T i : ℝ)) :
    0 ≤ (-1:ℝ)^(M.eRank.toNat+M✶.eRank.toNat+1)*
      (((diagonalExteriorSum T ht M hg).coeff M✶.eRank.toNat).coeff M.eRank.toNat) := by
  obtain ⟨w₁,w₂,hgen,hgen'⟩ := chart_generic_shifts (n+2)
  apply connected_exterior_sign_of_stable M hg T ht hT w₁ w₂ hgen
  intro A hA hAfalse
  let hnl : ∀ i,M.IsNonloop i := fun i=>(hc i (hg ▸ mem_univ i)).1
  let D := diagonalDilworth M (fun i _=>hnl i)
  have dGround : D.E=M.E := rfl
  have he : M.E.Nonempty := by rw [hg]; exact univ_nonempty
  have hDle := diagonal_rank_le_part M (fun i _=>hnl i) M.E Subset.rfl he
  have Dnat : zRank D M.E=(D.eRank.toNat : ℤ) := by rw [←dGround]; simp [zRank,eRk_ground]
  have Mnat : zRank M M.E=(M.eRank.toNat : ℤ) := by simp [zRank,eRk_ground]
  have rpos : 0 < M.eRank.toNat := by
    have h := zRank_mono M (singleton_subset_iff.mpr (hg ▸ mem_univ (0 : Fin (n+2))))
    rw [Mnat,show zRank M {0}=1 by simp [zRank,eRk_singleton_eq_one_iff.mpr (hnl 0)]] at h
    omega
  by_cases E : D.eRank.toNat=2*M.eRank.toNat-1
  · exact stable_transversal_nonpos_of_expected M w₁ w₂ hnl hgen' rpos E A hA
  · have hl : zRank D M.E < 2*zRank M M.E-1 := by
      change zRank D M.E≤2*zRank M M.E-1 at hDle
      rw [Dnat,Mnat] at hDle ⊢
      omega
    by_cases H : ∃ i, (true,i)∈A ∧ (false,i)∈A
    · obtain ⟨i,hi,hj⟩ := H
      exact (stableMixedEuler_zero_for_unlabelled M w₁ w₂ (hnl i) ∅ A hi hj).le
    · have h0 : ∀ i, ¬ ((true,i)∈A ∧ (false,i)∈A) := fun i hi=>H ⟨i,hi⟩
      let S : Finset (Fin (n+2)) := Finset.univ.filter (fun i=>(true,i)∈A)
      have Ea : A=Finset.univ.map (chartTagEmbedding S) := by
        refine (chart_full_transversal A hA h0).trans ?_
        rw [Finset.map_eq_image]
        congr 1
        funext i
        change ((decide ((true,i)∈A),i) : Bool×Fin (n+2))=(decide (i∈S),i)
        simp [S]
      have hAtrue := chartColorCount_total A
      rw [hAfalse,hA] at hAtrue
      have hn := chart_rank_corank M hg
      rw [Ea,chartTag_true_count,Finset.univ_inter] at hAtrue
      rw [Ea,stable_transversal_zero_deficient M hg hconn hnl w₁ w₂ hgen' hl S (by omega)]

#print axioms actual_connected_exterior_sign
end KiwiLean.Speyer.Structure.Cells
