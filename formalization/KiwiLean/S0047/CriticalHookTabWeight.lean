import KiwiLean.S0047.CriticalHookTabSplit

/-! Deleting an isolated retained corner multiplies the genuine skew tableau
weight-generating polynomial by the first power sum, once and without a
normalizing factor. This is valid in arbitrary finite alphabets and semirings. -/
namespace KiwiLean.S0047.CriticalHook
open OAI.Saxl TauCeti Finset MvPolynomial
noncomputable section
open scoped Classical
variable {m r:ℕ} (p:Level m r) (x:Cell) (cx:x∈corners m∩p.val.cells)

lemma old_entry {n:ℕ} (T:BoundedSkewSSYT n (descend p x cx).val (staircase m))
    (z:oldSites p) : ((skewCornerEquiv p x cx n T).1).1 z.val.1 z.val.2=T.1 z.val.1 z.val.2 :=
  labelsTab_at p.property.1 (forgetLetter p x cx (tabLabels T)) z

lemma corner_entry {n:ℕ} (T:BoundedSkewSSYT n (descend p x cx).val (staircase m)) :
  ((skewCornerEquiv p x cx n T).2:ℕ)=T.1 x.1 x.2 := rfl

theorem isolated_skew_weight {n:ℕ} (T:BoundedSkewSSYT n (descend p x cx).val (staircase m)) :
    T.weight=(skewCornerEquiv p x cx n T).1.weight+Finsupp.single (skewCornerEquiv p x cx n T).2 1 := by
  ext k
  let E:=skewCornerEquiv p x cx n T
  have sub:((staircase m).cells\p.val.cells).filter (fun z=>T.1 z.1 z.2=(k:ℕ)) =
       ((staircase m).cells\p.val.cells).filter (fun z=>E.1.1 z.1 z.2=(k:ℕ)) := by
    apply filter_congr;intro z hz;rw [show E.1.1 z.1 z.2=T.1 z.1 z.2 from old_entry p x cx T ⟨z,hz⟩]
  change T.weight k=E.1.weight k+(Finsupp.single E.2 1) k
  rw [BoundedSkewSSYT.weight_apply,BoundedSkewSSYT.weight_apply,
    SkewSemistandardYoungTableau.content_apply,SkewSemistandardYoungTableau.content_apply]
  have transported:=congrArg (fun w:Finset Cell=> #(w.filter (fun z=>T.1 z.1 z.2=(k:ℕ)))) (plus_sites p x cx)
  rw [transported,filter_insert,sub]
  by_cases eq:E.2=k
  · have h:T.1 x.1 x.2=(k:ℕ):=(corner_entry p x cx T).symm.trans (congrArg Fin.val eq)
    have nx:x∉((staircase m).cells\p.val.cells).filter (fun z=>E.1.1 z.1 z.2=(k:ℕ)):=fun hz=>corner_not_old p x cx (mem_filter.mp hz).1
    simp [h,eq,nx]
  · have h:T.1 x.1 x.2≠(k:ℕ):=fun hh=>eq (Fin.ext ((corner_entry p x cx T).trans hh))
    simp [h,eq]

theorem isolated_skew_polynomial (n:ℕ) (R:Type*) [CommSemiring R] :
    skewSchurPoly n R (descend p x cx).val (staircase m)=
      skewSchurPoly n R p.val (staircase m)*(∑i:Fin n,X i) := by
  rw [skewSchurPoly_eq_sum,skewSchurPoly_eq_sum,Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  let f (z:BoundedSkewSSYT n p.val (staircase m) × Fin n) : MvPolynomial (Fin n) R :=
    monomial z.1.weight 1 * X z.2
  calc
    _ = ∑z,f z :=by
      apply Fintype.sum_equiv (skewCornerEquiv p x cx n) _ f;intro T
      rw [isolated_skew_weight p x cx T]
      change monomial _ (1:R)=monomial _ (1:R)*monomial (Finsupp.single _ 1) (1:R)
      rw [monomial_mul_monomial,one_mul]
    _ = _ := by rw [Fintype.sum_prod_type]

#print axioms isolated_skew_weight
#print axioms isolated_skew_polynomial
end
end KiwiLean.S0047.CriticalHook
