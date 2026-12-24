module

public import KiwiLean.SpeyerP2bcSupport.P2bBalancedSigned
public import KiwiLean.SpeyerP2bcSupport.TightCutMinima

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate Matroid Set
open scoped Classical BigOperators

variable {E : Type*} [Finite E]

noncomputable def signedRankTop (M : Matroid E) : ℝ :=
  (-1:ℝ)^(circuitComponentCount M) * rankTop M

theorem tight_terminalDeficit (M : Matroid E) {H K Y : Set E}
    (hK : K⊆H) (hY : Y⊆H\K) :
    2*zRank ((M ↾ H) ／ K) Y - zCard Y =
      rankDeficit M (Y∪K) - rankDeficit M K := by
  let N := M ↾ H
  have rankEq := zRank_contract_add N hK hY
  have p := zCard_union (disjoint_sdiff_left.mono_left hY : Disjoint Y K)
  have he (X : Set E) (hX : X⊆N.E) : zRank N X=zRank M X := by
    have hh : X⊆H := hX
    simp only [N,zRank,restrict_eRk_eq _ hh]
  rw [he K hK,he _ (union_subset (hY.trans sdiff_subset) hK)] at rankEq
  unfold rankDeficit
  change _ = 2*zRank M (Y∪K)-zCard (Y∪K)-(2*zRank M K-zCard K)
  change 2*zRank (N ／ K) Y-zCard Y = _
  omega

/-- After fixing the receiving cut, the balanced components sum exactly to the
indicator of the minimum being the endpoint. A mark is just a required subset. -/
theorem signed_balanced_sum_of_tight_fullLoss_least (M : Matroid E)
    {B H K D : Set E} (hK : TightFullLoss M B H K) (hDK : D⊆K)
    (hmin : ∀ X, TightFullLoss M B H X → D⊆X → K⊆X)
    (hbound : ∀ X ⊆ H, X.Nonempty → rankDeficit M H ≤ rankDeficit M X) :
    letI : Fintype (Set E) := Fintype.ofFinite _
    (∑ X ∈ Finset.univ.filter (fun X=>TightFullLoss M B H X ∧ D⊆X),
      signedRankTop ((M ↾ H) ／ X)) = if K=H then 1 else 0 := by
  classical
  let N := (M ↾ H) ／ K
  let : Fintype (Set E) := Fintype.ofFinite _
  let : Fintype (Saturated N) := Fintype.ofFinite _
  have g : N.E=H\K := contract_ground _ _
  have hKsub := hK.2.1.1
  have hn : ∀ Y ⊆ N.E,zCard Y≤2*zRank N Y := by
    intro Y hy
    rw [g] at hy
    have H := tight_terminalDeficit M hKsub hy
    have Q := hbound (Y∪K) (union_subset (hy.trans sdiff_subset) hKsub) (hK.1.mono subset_union_right)
    rw [←hK.2.2] at Q
    change 2*zRank N Y-zCard Y = _ at H
    omega
  have hbal : balancedSaturated N N.E := by
    refine ⟨Subset.rfl,?_⟩
    have Z := tight_terminalDeficit M hKsub (show H\K⊆H\K from Subset.rfl)
    rw [sdiff_union_of_subset hKsub, hK.2.2,sub_self] at Z
    change 2*zRank N (H\K)-zCard (H\K)=0 at Z
    rw [g]
    omega
  let hni : Fact (∀ Y ⊆ N.E,zCard Y≤2*zRank N Y) := ⟨hn⟩
  let hbi : Fact (balancedSaturated N N.E) := ⟨hbal⟩
  let Z : Saturated N := ⟨∅,empty_subset _,by simp [zRank,zCard]⟩
  have f (Y : Saturated N) : TightFullLoss M B H (Y.val∪K) ∧ D⊆Y.val∪K := by
    have K' : Y.val⊆H\K := g ▸ Y.2.1
    have T : rankDeficit M (Y.val∪K) = rankDeficit M K := by
      have R := tight_terminalDeficit M hKsub K'
      change 2*zRank N Y.val-zCard Y.val = _ at R
      rw [Y.2.2,sub_self] at R
      omega
    refine ⟨⟨hK.1.mono subset_union_right,?_,T.trans hK.2.2⟩,hDK.trans subset_union_right⟩
    rw [union_comm]
    exact fullLoss_union_left M B H hK.2.1 (K'.trans sdiff_subset)
  have u (X : Set E) (hx : TightFullLoss M B H X ∧ D⊆X) : balancedSaturated N (X\K) := by
    have S : X\K⊆H\K := sdiff_subset_sdiff_left hx.1.2.1.1
    refine ⟨g.symm ▸ S,?_⟩
    have J := tight_terminalDeficit M hKsub S
    rw [sdiff_union_of_subset (hmin X hx.1 hx.2),hx.1.2.2,hK.2.2,sub_self] at J
    change 2*zRank N (X\K)-zCard (X\K)=0 at J
    omega
  calc
    _ = ∑ Y : Saturated N,signedRankTop (N ／ Y.val) := by
      refine (Finset.sum_bij (fun Y _=>Y.val∪K) ?_ ?_ ?_ ?_).symm
      · intro Y _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,f Y⟩
      · intro X _ Y _ he
        apply Subtype.ext
        have hKX : Disjoint X.val K := disjoint_sdiff_left.mono_left (g ▸ X.2.1)
        have hKY : Disjoint Y.val K := disjoint_sdiff_left.mono_left (g ▸ Y.2.1)
        exact (union_sdiff_cancel_right hKX.inter_eq.subset).symm.trans
          ((congrArg (fun W => W\K) he).trans (union_sdiff_cancel_right hKY.inter_eq.subset))
      · intro X hx
        have T := (Finset.mem_filter.mp hx).2
        exact ⟨⟨X\K,u X T⟩,Finset.mem_univ _,sdiff_union_of_subset (hmin X T.1 T.2)⟩
      · intro Y _
        rw [show N ／ Y.val = (M ↾ H) ／ (Y.val∪K) by dsimp only [N]; rw [contract_contract,union_comm]]
    _ = if Z.val=N.E then 1 else 0 := by
      have hA : (Finset.univ.filter (Z ≤ ·) : Finset (Saturated N))=Finset.univ := by
        ext Y
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
        exact empty_subset _
      have Q := balanced_terminal_sum N Z
      rw [hA] at Q
      exact Q
    _ = _ := by
      apply if_congr _ rfl rfl
      rw [g]
      change ∅=H\K ↔ K=H
      constructor
      · intro e
        exact hKsub.antisymm (sdiff_eq_empty.mp e.symm)
      · intro e
        simp [e]

noncomputable def tightOccupation (M : Matroid E) (B H D : Set E) : ℝ :=
  if ∀ X, TightFullLoss M B H X → D⊆X → H⊆X then 1 else 0

theorem tight_terminalSum_eq_occupation (M : Matroid E) (hcon : CircuitConnected M)
    {B H D : Set E} (hB : B.Nonempty) (hH : H.Nonempty) (hd : Disjoint H B) (hE : H∪B=M.E)
    (hb : rankDeficit M H ≤ 1) (hbound : ∀ X ⊆ H, X.Nonempty → rankDeficit M H ≤ rankDeficit M X)
    (hD : D⊆H) :
    letI : Fintype (Set E) := Fintype.ofFinite _
    (∑ X ∈ Finset.univ.filter (fun X=>TightFullLoss M B H X ∧ D⊆X),
      signedRankTop ((M ↾ H) ／ X)) = tightOccupation M B H D := by
  classical
  obtain ⟨K,hK,hDK,hmin⟩ := tightFullLoss_least_containing M hcon hB hH hd hE hb hbound D hD
  have H := signed_balanced_sum_of_tight_fullLoss_least M hK hDK hmin hbound
  unfold tightOccupation
  rw [H]
  apply if_congr _ rfl rfl
  constructor
  · intro e X hx hdx
    exact e ▸ hmin X hx hdx
  · intro hi
    exact hK.2.1.1.antisymm (hi K hK hDK)

theorem weighted_tight_terminal_sum_eq_indicators (M : Matroid E) (hcon : CircuitConnected M)
    {B H : Set E} (hB : B.Nonempty) (hH : H.Nonempty) (hd : Disjoint H B) (hE : H∪B=M.E)
    (hb : rankDeficit M H ≤ 1) (hbound : ∀ X ⊆ H, X.Nonempty → rankDeficit M H ≤ rankDeficit M X)
    (R : Set E) :
    letI : Fintype (Set E) := Fintype.ofFinite _
    (∑ X ∈ Finset.univ.filter (TightFullLoss M B H),
      (((rankDeficit M X+zCard (R∩X)):ℤ):ℝ)*signedRankTop ((M ↾ H) ／ X)) =
      (rankDeficit M H : ℝ)*tightOccupation M B H ∅ +
      ∑ a ∈ (Set.toFinite (R∩H)).toFinset,tightOccupation M B H {a} := by
  classical
  let : Fintype (Set E) := Fintype.ofFinite _
  let S : Finset (Set E) := Finset.univ.filter (TightFullLoss M B H)
  let A : Finset E := (Set.toFinite (R∩H)).toFinset
  let u (X : Set E) := signedRankTop ((M ↾ H) ／ X)
  have f (X : Set E) (hx : X∈S) :
      (((rankDeficit M X+zCard (R∩X)):ℤ):ℝ) =
        (rankDeficit M H : ℝ)+(∑ a∈A,if a∈X then (1:ℝ) else 0) := by
    have Hx := (Finset.mem_filter.mp hx).2
    have Eq : A.filter (·∈X)=(Set.toFinite (R∩X)).toFinset := by
      ext a
      have hh := @Hx.2.1.1 a
      simp only [A,Finset.mem_filter,Set.Finite.mem_toFinset,mem_inter_iff]
      tauto
    push_cast
    rw [Hx.2.2,←Finset.sum_filter,Eq,Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [zCard_ncard,Set.ncard_eq_toFinset_card (R∩X) (Set.toFinite _)]
    simp
  change (∑ X∈S,(((rankDeficit M X+zCard (R∩X)):ℤ):ℝ)*u X) = _
  calc
    _ = ∑ X∈S,((rankDeficit M H : ℝ)+(∑ a∈A,if a∈X then (1:ℝ) else 0))*u X :=
      Finset.sum_congr rfl fun X hx => congrArg (fun z=>z*u X) (f X hx)
    _ = ((rankDeficit M H : ℝ)*(∑ X∈S,u X))+
        ∑ a∈A, ∑ X∈S, if a∈X then u X else 0 := by
      simp only [add_mul,Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_mul,ite_mul,one_mul,zero_mul]
      rw [Finset.sum_comm (s:=S) (t:=A)]
    _ = _ := by
      have terminal := tight_terminalSum_eq_occupation M hcon hB hH hd hE hb hbound (D:=∅) (empty_subset _)
      simp only [empty_subset,and_true] at terminal
      change ∑ X∈S,u X = _ at terminal
      rw [terminal]
      congr 1
      apply Finset.sum_congr rfl
      intro a ha
      have aH : a∈H := (Set.Finite.mem_toFinset _ |>.mp ha).2
      have T := tight_terminalSum_eq_occupation M hcon hB hH hd hE hb hbound
        (D:={a}) (singleton_subset_iff.mpr aH)
      have V : S.filter (a∈·) = Finset.univ.filter (fun X=>TightFullLoss M B H X ∧ {a}⊆X) := by
        ext X; simp only [S,Finset.mem_filter,Finset.mem_univ,true_and,singleton_subset_iff]
      rw [←Finset.sum_filter,V]
      exact T


#print axioms signed_balanced_sum_of_tight_fullLoss_least
#print axioms weighted_tight_terminal_sum_eq_indicators
end KiwiLean.Speyer.Structure.Cells
