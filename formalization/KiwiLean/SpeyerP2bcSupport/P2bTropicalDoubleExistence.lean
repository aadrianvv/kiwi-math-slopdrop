module

public import KiwiLean.SpeyerP2bcSupport.P2bFinitePrice
public import KiwiLean.SpeyerP2bcSupport.P2bDilworthRepeatedBases
public import KiwiLean.SpeyerP2bcSupport.P2bOptimalBaseLabel

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open KiwiLean.Speyer.Structure Matroid Set
open scoped Classical BigOperators

variable {E : Type} [Fintype E]

noncomputable def matroidBaseBit (B : Set E) (i : E) : ℝ := if i∈B then 1 else 0

theorem baseScore_as_bit_sum (w : E→ℝ) (B : Set E) :
    baseScore w B=∑ i,w i*matroidBaseBit B i := by
  have E₀ : (Set.toFinite B).toFinset=Finset.univ.filter (fun i=>i∈B) := by ext i; simp
  unfold baseScore matroidBaseBit
  rw [E₀,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i∈B <;> simp [h]

noncomputable def matroidBasePairData (M : Matroid E) (w₁ w₂ : E→ℝ)
    (j : {B // M.IsBase B}×{B // M.IsBase B}) : (E→ℝ)×ℝ :=
  (fun i=>matroidBaseBit j.1.val i+matroidBaseBit j.2.val i,
    baseScore w₁ j.1.val+baseScore w₂ j.2.val)

theorem matroidBasePairData_price (M : Matroid E) (w₁ w₂ p : E→ℝ)
    (j : {B // M.IsBase B}×{B // M.IsBase B}) :
    pricedValue p (matroidBasePairData M w₁ w₂ j)=
      baseScore (fun i=>p i+w₁ i) j.1.val+baseScore (fun i=>p i+w₂ i) j.2.val := by
  simp only [pricedValue,matroidBasePairData,baseScore_as_bit_sum,add_mul,mul_add,Finset.sum_add_distrib]
  ring

theorem diagIndependent_ground_tropical_realization (M : Matroid E) (hG : M.E=univ)
    (hI : diagonalDilworthIndep M M.E) (w₁ w₂ : E→ℝ) :
    ∃ p : E→ℝ, ∀ e : E, e∈tropicalLabel M w₁ p∩tropicalLabel M w₂ p := by
  cases isEmpty_or_nonempty E with
  | inl he =>
    let _ := he
    exact ⟨fun _=>0,fun e=>isEmptyElim e⟩
  | inr ne =>
    let _ := ne
    let J := {B // M.IsBase B}×{B // M.IsBase B}
    let v := matroidBasePairData M w₁ w₂
    have H (e : E) : ∃ j : J, (∀ i,1≤(v j).1 i) ∧ (v j).1 e=2 := by
      have eG : e∈M.E := hG ▸ Set.mem_univ e
      obtain ⟨A,B,hA,hB,hU,he⟩ := diagonal_indep_pairs_with_overlap M hI eG
      obtain ⟨L,hL,hAL⟩ := hA.exists_isBase_superset
      obtain ⟨R,hR,hBR⟩ := hB.exists_isBase_superset
      refine ⟨(⟨L,hL⟩,⟨R,hR⟩),?_,?_⟩
      · intro i
        have hI : i∈A∪B := (hU.trans hG).symm ▸ Set.mem_univ i
        rcases hI with h|h
        · change 1 ≤ matroidBaseBit L i+matroidBaseBit R i
          simp [matroidBaseBit,hAL h]; split <;> norm_num
        · change 1 ≤ matroidBaseBit L i+matroidBaseBit R i
          simp [matroidBaseBit,hBR h]; split <;> norm_num
      · have hh : e∈A∩B := he.symm ▸ mem_singleton e
        change matroidBaseBit L e+matroidBaseBit R e=2
        norm_num [matroidBaseBit,hAL hh.1,hBR hh.2]
    choose j hj hj₂ using H
    let a : ℝ := 1/(Fintype.card E:ℝ)
    have ap : 0<a := by dsimp [a]; positivity
    have ws : ∑ _ : E,a=1 := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,a]
      field_simp
    let x := ∑ e : E,a • v (j e)
    have hx : x∈convexHull ℝ (range v) :=
      mem_convexHull_of_exists_fintype (fun _ : E=>a) (fun e=>v (j e)) (fun _=>ap.le) ws (fun _=>mem_range_self _) rfl
    have hz (i : E) : 1<(x : (E→ℝ)×ℝ).1 i := by
      have e : (x : (E→ℝ)×ℝ).1 i=∑ u,a*(v (j u)).1 i := by
        simp [x,Prod.fst_sum,Finset.sum_apply]
      rw [e,←ws]
      apply Finset.sum_lt_sum
      · intro u _
        convert mul_le_mul_of_nonneg_left (hj u i) ap.le using 1
        ring
      · exact ⟨i,Finset.mem_univ _,by rw [hj₂ i]; linarith⟩
    obtain ⟨p,hp⟩ := finite_convex_price_selectors v ⟨x,hx,hz⟩
    refine ⟨p,?_⟩
    intro e
    obtain ⟨b,hb,hmax⟩ := hp e
    have eb : e∈b.1.val ∧ e∈b.2.val := by
      change 1 < matroidBaseBit b.1.val e+matroidBaseBit b.2.val e at hb
      by_cases h₁ : e∈b.1.val <;> by_cases h₂ : e∈b.2.val
      · exact ⟨h₁,h₂⟩
      all_goals norm_num [matroidBaseBit,h₁,h₂] at hb
    have L (A : Set E) (hA : M.IsBase A) :
        baseScore (fun i=>p i+w₁ i) A≤baseScore (fun i=>p i+w₁ i) b.1.val := by
      have H := hmax (⟨A,hA⟩,b.2)
      change pricedValue p (matroidBasePairData M w₁ w₂ (⟨A,hA⟩,b.2)) ≤
        pricedValue p (matroidBasePairData M w₁ w₂ b) at H
      simp only [matroidBasePairData_price] at H
      linarith
    have R (A : Set E) (hA : M.IsBase A) :
        baseScore (fun i=>p i+w₂ i) A≤baseScore (fun i=>p i+w₂ i) b.2.val := by
      have H := hmax (b.1,⟨A,hA⟩)
      change pricedValue p (matroidBasePairData M w₁ w₂ (b.1,⟨A,hA⟩)) ≤
        pricedValue p (matroidBasePairData M w₁ w₂ b) at H
      simp only [matroidBasePairData_price] at H
      linarith
    exact ⟨tropical_label_of_optimal_base M w₁ p b.1.property L eb.1,
      tropical_label_of_optimal_base M w₂ p b.2.property R eb.2⟩

#print axioms diagIndependent_ground_tropical_realization
end KiwiLean.Speyer.Structure.Penultimate
