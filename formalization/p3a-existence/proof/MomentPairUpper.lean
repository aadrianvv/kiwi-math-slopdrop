import MomentPairPositive

namespace KiwiLean.P3a
open scoped BigOperators Classical

theorem pair_local_mass_le {ι ν : Type*} [Fintype ν]
    (C : Finset ι) (hC : C.card=2)
    (neg : ν≃ν) (f : ν→ℚ) (hf : Function.Injective f) (hn : ∀ i,f (neg i)=-f i)
    (a : ν→ℝ) (ha : ∀ i,a (neg i)=a i) :
    (∑ x∈localMinimalWords C f,∏ i,a (x i)) ≤ ∑ j,(a j)^2 := by
  classical
  let e : Fin 2≃C := Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,hC])
  let T := localMinimalWords C f
  have H (x : C→ν) (hx : x∈T) : x (e 1) = neg (x (e 0)) := by
    have H := ((Finset.mem_filter.mp hx).2).2.1
    rw [←e.sum_comp (f∘x),Fin.sum_univ_two] at H
    apply hf
    rw [hn]
    change f (x (e 0)) + f (x (e 1))=0 at H
    linarith only [H]
  let p (x : C→ν) := x (e 0)
  have hp : Set.InjOn p ↑T := by
    intro x hx y hy hw
    funext j
    rw [←e.apply_symm_apply j]
    have hX (k : Fin 2) : x (e k) = y (e k) := by
      fin_cases k
      · exact hw
      · exact (H x hx).trans ((congrArg neg hw).trans (H y hy).symm)
    exact hX _
  have hmass (x : C→ν) (hx : x∈T) : (∏ i,a (x i))=(a (p x))^2 := by
    change (∏ i,(a∘x) i)=_
    rw [←e.prod_comp (a∘x),Fin.prod_univ_two]
    change a (x (e 0))*a (x (e 1))=(a (x (e 0)))^2
    rw [H x hx,ha,pow_two]
  calc
    _ = ∑ x∈T,(a (p x))^2 := Finset.sum_congr rfl hmass
    _ = ∑ j∈T.image p,(a j)^2 := (Finset.sum_image (f:=fun i => (a i)^2) hp).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)

theorem cardinal_pairs_partition {ι : Type*} [Fintype ι]
    (B : Finset (Finset ι)) (hB : B.biUnion id=Finset.univ)
    (hD : (B : Set (Finset ι)).PairwiseDisjoint id) (h₂ : ∀ C∈B,C.card=2) :
    Fintype.card ι=2*B.card := by
  have H := Finset.card_biUnion (s:=B) (t:=id) hD
  rw [hB,Finset.card_univ] at H
  rw [H,mul_comm 2,←Finset.sum_const_nat]
  exact fun C hC => h₂ C hC

#print axioms pair_local_mass_le
end KiwiLean.P3a
