module

public import KiwiLean.SpeyerP2bcSupport.P2bRawBraidComparison
public import KiwiLean.SpeyerP2bcSupport.P2bRawBoxArrangement

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate Matroid Set
open scoped Classical BigOperators

variable {n : ℕ}

theorem orderPointLabel_centerScores (M : Matroid (Fin (n+1)))
    (p w : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    orderPointLabel M (centerScores (p+w)) i ↔ i∈tropicalLabel M w p := by
  have E : {j | j∈M.E ∧ (centerScores (p+w)).val i < (centerScores (p+w)).val j} =
      higherCoordinates M w p i := by
    ext j
    simp only [higherCoordinates,mem_ofPred_eq,and_congr_right_iff]
    intro _
    have H := centerScores_diff (p+w) j i
    simp only [Pi.add_apply] at H
    constructor <;> intro H' <;> linarith
  simp only [orderPointLabel,tropicalLabel,mem_ofPred_eq,E]

theorem rawChartTag_at_representative (M : Matroid (Fin (n+1)))
    (w₁ w₂ l u : Fin (n+1) → ℝ) (s : RawTropicalProfiles w₁ w₂ l u)
    (b : Bool) (i : Fin (n+1)) :
    (b,i) ∈ rawChartTag M w₁ w₂ l u s ↔
      orderPointLabel M (centerScores (s.property.1.choose+(if b then w₁ else w₂))) i := by
  rw [orderPointLabel_centerScores]
  exact rawChartTag_exact M w₁ w₂ l u s s.property.1.choose_spec (b,i)

noncomputable def orderedQuotientLocalization (M : Matroid (Fin (n+1)))
    (T : Fin (n+1)→ℝˣ) (u v : ℝ) : ℝ :=
  ∑ s : FinOrder (n+1),
    localQuotientProduct (orderBasisFlag M s) (fun i=>(T (s i) : ℝ)) u *
    localQuotientProduct (orderBasisFlag M s) (fun i=>(T (s i) : ℝ)) v /
    ratioPathDenom (List.ofFn (fun i=>(T (s i) : ℝ)))

theorem exact_raw_quotient_localization (M : Matroid (Fin (n+1))) (hM : M.E=univ)
    (w₁ w₂ l u : Fin (n+1) → ℝ) (hgen : LinearIndependent ℚ (w₂-w₁))
    (hcap : CapturesShiftedFaces w₁ w₂ l u) (T : Fin (n+1)→ℝˣ)
    (hT : Function.Injective T) (x y : ℝ) :
    let I := RawTropicalProfiles w₁ w₂ l u
    let _ := Fintype.ofFinite I
    orderedQuotientLocalization M T x y =
      ∑ i : I, (rawChartWeight w₁ w₂ l u i : ℝ) *
        ∏ a ∈ Finset.univ \ rawChartTag M w₁ w₂ l u i,
          (1+(if a.1 then x else y)*(T a.2 : ℝ)) := by
  intro I inst
  let : Fintype I := inst
  let p (i : I) := rawCenteredScore w₁ w₂ l u i
  let d := centerScores (w₁-w₂)
  let q (i : I) := p i-d
  let w (i : I) : ℝ := ((rawIntegerChartWeight w₁ w₂ l u i : ℤ) : ℝ)
  let z (i : Fin (n+1)) : ℝ := T i
  have hz : Function.Injective z := fun i j he=>hT (Units.ext he)
  have hn : ∀ i, z i≠0 := fun i=>(T i).ne_zero
  have E := multiplicative_tropical_comparison_of_pair_mass M M hM hM z hz hn p q w x y
    (fun i=>exists_refining_order (p i)) (fun i=>exists_refining_order (q i))
    (fun s t=>rawProfile_scalar_pair w₁ w₂ l u hgen hcap T hT s t)
  change _ = _ at E
  unfold orderedQuotientLocalization
  change (∑ s : FinOrder (n+1),
      localQuotientProduct (orderBasisFlag M s) (z ∘ s) x *
      localQuotientProduct (orderBasisFlag M s) (z ∘ s) y /
      ratioPathDenom (List.ofFn (z ∘ s))) = _
  rw [E]
  apply Finset.sum_congr rfl
  intro i _
  have W : w i = (rawChartWeight w₁ w₂ l u i : ℝ) := by
    simp [w,rawIntegerChartWeight,rawChartWeight]
  rw [W,mul_assoc]
  congr 1
  have Hp (a : Fin (n+1)) : orderPointLabel M (p i) a ↔ (true,a)∈rawChartTag M w₁ w₂ l u i :=
    (rawChartTag_at_representative M w₁ w₂ l u i true a).symm
  have Hq (a : Fin (n+1)) : orderPointLabel M (q i) a ↔ (false,a)∈rawChartTag M w₁ w₂ l u i := by
    change orderPointLabel M (centerScores (i.property.1.choose+w₁)-centerScores (w₁-w₂)) a ↔ _
    rw [centerScores_second]
    exact (rawChartTag_at_representative M w₁ w₂ l u i false a).symm
  simp only [Hp,Hq]
  have K : (Finset.univ \ rawChartTag M w₁ w₂ l u i) =
      Finset.univ.filter (fun a=>a ∉ rawChartTag M w₁ w₂ l u i) := by
    ext a; simp
  rw [K,Finset.prod_filter,Fintype.prod_prod_type,Fintype.prod_bool]
  simp only [Bool.false_eq_true,ite_false,ite_true,z]
  congr 1 <;> apply Finset.prod_congr rfl <;> intro j _ <;> split <;> simp_all

#print axioms exact_raw_quotient_localization
end KiwiLean.Speyer.Structure.Cells
