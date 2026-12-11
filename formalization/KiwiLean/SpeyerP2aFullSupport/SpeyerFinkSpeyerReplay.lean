module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerBasisHilbert
public import KiwiLean.SpeyerP2aFullSupport.SpeyerTorusReplay

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Matroid MvPolynomial
open scoped BigOperators Classical MonoidAlgebra
variable {n : ℕ} {K : Type*} [Field K] [Algebra ℚ K]

noncomputable def exteriorWeight (T : Fin (n+2) → Kˣ) (u v : K) (B : Set (Fin (n+2))) : K :=
  ∏ i, if i ∈ B then 1+u/(T i : K) else 1+v*(T i : K)

noncomputable def classicalF0 (T : Fin (n+2) → Kˣ) (hT : Function.Injective T)
    (M : Matroid (Fin (n+2))) (hM : M.E = Set.univ) (u v : K) : K :=
  ∑ B ∈ Finset.univ.filter (fun B => M.IsBase B),
    basisHilbert (torusScalar T) (torusScalar_root_ne T hT) M hM B * exteriorWeight T u v B

theorem orderedHilbert_eval_den (T : Fin (n+2) → Kˣ) (s : FinOrder (n+2)) :
    orderedHilbert (torusScalar T) s =
      (∏ k : Fin (n+1), (T (s k.castSucc) : K)) /
        eval (fun i => (T i : K)) (pathDen s) := by
  rw [orderedHilbert_torus,pathDen,map_prod]
  simp only [map_sub,eval_X]
  have H (k : Fin (n+1)) :
      1-(T (s k.succ) : K)/(T (s k.castSucc) : K) =
        ((T (s k.castSucc) : K)-(T (s k.succ) : K))/(T (s k.castSucc) : K) := by
    field_simp
  simp only [H,Finset.prod_div_distrib,inv_div]

theorem greedyFlag_mem (M : Matroid (Fin (n+2))) (s : FinOrder (n+2)) (k : Fin (n+2)) :
    s k ∈ greedyPrefixSet M s (n+2) ↔ orderBasisFlag M s k = true := by
  change (atPos s (s k) < n+2 ∧ orderBasisFlag M s (s.symm (s k)) = true) ↔ _
  simp [atPos,k.isLt]

omit [Algebra ℚ K] in
theorem exteriorWeight_order (M : Matroid (Fin (n+2))) (T : Fin (n+2) → Kˣ)
    (s : FinOrder (n+2)) (u v : K) :
    exteriorWeight T u v (greedyPrefixSet M s (n+2)) =
      ∏ k, if orderBasisFlag M s k then 1+u/(T (s k) : K) else 1+v*(T (s k) : K) := by
  unfold exteriorWeight
  exact ((Equiv.prod_comp s _).symm).trans
    (Finset.prod_congr rfl fun k _ => by simp only [greedyFlag_mem])

omit [Algebra ℚ K] in
theorem eval_chamberWeight_factored (M : Matroid (Fin (n+2))) (hM : M.E = Set.univ)
    (hC : ∀ i, ¬M.IsColoop i) (T : Fin (n+2) → Kˣ) (s : FinOrder (n+2)) (u v : K) :
    eval (fun i => (T i : K)) (chamberWeight s (orderBasisFlag M s) u v) =
      (∏ k : Fin (n+1), (T (s k.castSucc) : K)) *
        exteriorWeight T u v (greedyPrefixSet M s (n+2)) := by
  let f (k : Fin (n+2)) : K := if k.val=n+1 then 1 else (T (s k) : K)
  have hf : (∏ k, f k) = ∏ k : Fin (n+1), (T (s k.castSucc) : K) := by
    rw [Fin.prod_univ_castSucc]
    have hlast : f (Fin.last (n+1))=1 := by simp [f]
    rw [hlast,mul_one]
    exact Finset.prod_congr rfl (fun k _ => by
      have h : k.val ≠ n+1 := k.isLt.ne
      simp [f,h])
  unfold chamberWeight
  rw [map_prod,← hf,exteriorWeight_order,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro k _
  have hg (b l : Bool) :
      eval (fun i => (T i : K)) (reducedFactor (X (s k)) (C u) (C v) b l) =
        reducedFactor (T (s k) : K) u v b l := by
    cases b <;> cases l <;> simp [reducedFactor]
  rw [hg]
  by_cases hk : k.val=n+1
  · have H : k=Fin.last (n+1) := Fin.ext hk
    have H'' : orderBasisFlag M s k = false := by rw [H]; exact orderBasisFlag_last M s hM hC
    simp [reducedFactor,hk,f,H'']
  · cases h : orderBasisFlag M s k
    · simp [reducedFactor,hk,f]
      ring
    · simp [reducedFactor,hk,f]
      field_simp

theorem classicalF0_eq_chamber_sum (M : Matroid (Fin (n+2))) (hM : M.E = Set.univ)
    (hC : ∀ i, ¬M.IsColoop i) (T : Fin (n+2) → Kˣ) (hT : Function.Injective T) (u v : K) :
    classicalF0 T hT M hM u v =
      ∑ s, eval (fun i => (T i : K)) (chamberWeight s (orderBasisFlag M s) u v) /
        eval (fun i => (T i : K)) (pathDen s) := by
  rw [classicalF0,weighted_basisHilbert_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [orderedHilbert_eval_den,eval_chamberWeight_factored M hM hC]
  ring

theorem classicalF0_coordinate_independence [CharZero K] (M : Matroid (Fin (n+2)))
    (hM : M.E = Set.univ) (hN : ∀ i, M.IsNonloop i) (hC : ∀ i, ¬M.IsColoop i)
    (T U : Fin (n+2) → Kˣ) (hT : Function.Injective T) (hU : Function.Injective U) (u v : K) :
    classicalF0 T hT M hM u v = classicalF0 U hU M hM u v := by
  obtain ⟨c,hc⟩ := actual_chamber_eval_constant M hM hN hC u v
  rw [classicalF0_eq_chamber_sum M hM hC,classicalF0_eq_chamber_sum M hM hC,
    hc _ (fun a b h => hT (Units.ext h)),hc _ (fun a b h => hU (Units.ext h))]

#print axioms classicalF0_eq_chamber_sum
#print axioms classicalF0_coordinate_independence
end KiwiLean.Speyer.Structure
