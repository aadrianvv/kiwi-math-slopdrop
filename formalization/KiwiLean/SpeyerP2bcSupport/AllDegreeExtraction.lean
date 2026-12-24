module

public import KiwiLean.SpeyerP2aFull

@[expose] public section
namespace KiwiLean.Speyer.Structure
open Matroid Set Polynomial
open scoped Classical BigOperators Polynomial

noncomputable def orderDegreeCore {n : ℕ} (M : Matroid (Fin (n+2))) (a : Fin (n+2)→ℝ)
    (s : FinOrder (n+2)) (i : ℕ) : ℝ :=
  (∏ k∈orderQ M s,a (s k)) *
    (∏ k∈orderA M s, (1+C (-a (s k))*X)).coeff ((orderA M s).card-i) / orderD a s

noncomputable def orderDegreeWeight {n : ℕ} (M : Matroid (Fin (n+2))) (a : Fin (n+2)→ℝ)
    (s : FinOrder (n+2)) (i : ℕ) : ℝ :=
  (∏ k∈orderQ M s,a (s k)) *
    (∏ k∈orderA M s, (1+C (-a (s k))*X)).coeff ((orderA M s).card-i) *
    (∏ k∈orderW M s, (1+C (-a (s k))*X)).coeff (i-1) / orderD a s

theorem orderDegree_scaled {n : ℕ} (M : Matroid (Fin (n+2))) (a : Fin (n+2)→ℝ)
    (ha : Function.Injective a) (h : ℝ) (hh : h ≠ 0) (s : FinOrder (n+2))
    (i : ℕ) (h0 : 1≤ i) (hA : i≤(orderA M s).card) :
    h^(i-1) * (hOrderPoly M (fun j=>1-h*a j) s).coeff i =
      orderDegreeCore M a s i * ∏ k∈orderW M s,(1-h*a (s k)) := by
  rw [lin_order_poly,coeff_C_mul,Vieta_real_scaled_coeff _ (fun k=>-a (s k)) _ hA]
  unfold orderDegreeCore
  have hp : (orderQ M s).card + ((orderA M s).card-i)+(i-1)=n+1 := by
    have := orderAQ_card M s
    omega
  have hD := orderD_ne_zero a ha s
  field_simp
  rw [←hp,pow_add,pow_add]
  ring

theorem extract_all_poles {S I : Type*} [Fintype S] (a : S→I→ℝ)
    (w : S→Finset I) (c : S→ℝ) (g : ℝ) (d : ℕ) (V : Set ℝ)
    (hV : V.Infinite)
    (he : ∀ h∈V,h^d*g = ∑ s,c s * ∏ i∈w s,(1-h*a s i)) :
    g = ∑ s,c s * (∏ i∈w s,(1+C (-a s i)*X)).coeff d := by
  let P : ℝ[X] := ∑ s,C (c s)*∏ i∈w s,(1+C (-a s i)*X)
  have eqP : X^d*C g=P := by
    apply eq_of_infinite_eval_eq
    apply hV.mono
    intro h hh
    simpa [P,eval_finsetSum,eval_prod,mul_comm h,sub_eq_add_neg,neg_mul] using (mul_comm g (h^d)).trans (he h hh)
  have ec := congrArg (fun Q : ℝ[X]=>Q.coeff d) eqP
  change (X^d*C g).coeff d =
    (∑ s,C (c s)*∏ i∈w s,(1+C (-a s i)*X)).coeff d at ec
  simpa only [coeff_X_pow_mul',le_refl,ite_true,Nat.sub_self,coeff_C_zero,finsetSum_coeff,coeff_C_mul] using ec

theorem classicalHPoly_coeff_pos {n : ℕ} (M : Matroid (Fin (n+2))) (hg : M.E=univ)
    (hN : ∀ i,M.IsNonloop i) (hC : ∀ i,¬M.IsColoop i)
    (T : Fin (n+2)→ℝˣ) (ht : Function.Injective T) (a : Fin (n+2)→ℝ)
    (ha : Function.Injective a) {i : ℕ} (hi : 1≤ i) (hri : i ≤ M.eRank.toNat) :
    (classicalHPoly M (fun j=>(T j:ℝ))).coeff i=∑ s,orderDegreeWeight M a s i := by
  have R := extract_all_poles (fun (s : FinOrder (n+2)) k=>a (s k)) (orderW M)
    (fun s=>orderDegreeCore M a s i) ((classicalHPoly M (fun j=>(T j:ℝ))).coeff i)
    (i-1) _ (valid_character_infinite a) ?_
  · refine R.trans (Finset.sum_congr rfl fun s _=>?_ )
    unfold orderDegreeWeight orderDegreeCore
    ring
  · intro h hh
    change h ≠ 0 ∧ ∀ j,1-h*a j≠0 at hh
    let U (j : Fin (n+2)) : ℝˣ := Units.mk0 _ (hh.2 j)
    have hU : Function.Injective U := by
      intro j k K
      apply ha
      have K' := congrArg (fun u : ℝˣ=>(u:ℝ)) K
      change 1-h*a j=1-h*a k at K'
      exact mul_left_cancel₀ hh.1 (by linarith)
    rw [classicalHPoly_independent M hg hN hC T U ht hU]
    change h^(i-1)*(classicalHPoly M (fun j=>1-h*a j)).coeff i=_
    rw [classicalHPoly,finsetSum_coeff,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    apply orderDegree_scaled M a ha h hh.1 s i hi
    rwa [orderA_card M hg s]

theorem actualG_coeff_positive_degree_connected {E : Type*} [Finite E] {n : ℕ}
    (M : Matroid E) (hm : CircuitConnected M) (f : Fin (n+2)→E)
    (hf : Function.Injective f) (hg : range f=M.E)
    {i : ℕ} (hi : 1≤ i) (hri : i ≤ M.eRank.toNat) (a : Fin (n+2)→ℝ)
    (ha : Function.Injective a) :
    (actualG M).coeff i=(-1:ℝ)^(1+i) * ∑ s,orderDegreeWeight (M.comap f) a s i := by
  have hs : M.E.ncard=n+2 := by rw [←hg,Set.ncard_range_of_injective hf,Nat.card_fin]
  have he : M.E.Nonempty := hg ▸ range_nonempty f
  have hc : cleanGround M := fun e he=>connected_nonloop_and_noncoloop M hm (by omega) he
  let T := standardCharacters (n+2)
  have ht := standardCharacters_injective (n+2)
  rw [actualG_connected M hm he (by omega),gFromH_coeff,
    actualH_eq_chart M f hf hg hc T ht]
  rw [classicalHPoly_coeff_pos (M.comap f) (chart_ground M f hg)
    (fun j=>(chart_nonloop M f j).mpr (hc _ (hg ▸ mem_range_self j)).1)
    (fun j=>(chart_coloop M f hf hg j).not.mpr (hc _ (hg ▸ mem_range_self j)).2)
    T ht a ha hi (by rwa [chart_rank M f hg])]

#print axioms actualG_coeff_positive_degree_connected
end KiwiLean.Speyer.Structure
