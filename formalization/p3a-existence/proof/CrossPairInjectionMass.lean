import CrossPairRepeats

namespace KiwiLean.P3a
open scoped BigOperators Classical

theorem repeated_two_positions_mass_bound {ν : Type*} [Fintype ν]
    (k : ℕ) (b : ν→ℝ) (δ : ℝ) (hb : ∀ i,0≤b i) (hδ : ∀ i,b i≤δ)
    (i j : Fin (k+2)) (hij : i≠j) :
    (∑ x∈Finset.univ.filter (fun x : Fin (k+2)→ν => x i=x j),
      ∏ l,b (x l)) ≤ δ*(∑ y,b y)^(k+1) := by
  classical
  let e := Equiv.swap (0:Fin (k+2)) i
  let j' := e.symm j
  have hj : j'≠0 := by
    intro hh
    have H := congrArg e hh
    rw [show e j'=j from e.apply_symm_apply j,show e 0=i from Equiv.swap_apply_left _ _] at H
    exact hij H.symm
  let i₁ : Fin (k+2) := (0:Fin (k+1)).succ
  have hi₀ : (0:Fin (k+2))≠i₁ := (Fin.succ_ne_zero _).symm
  let p := (Equiv.swap i₁ j').trans e
  have hp0 : p 0=i := by
    change e (Equiv.swap i₁ j' 0)=i
    rw [Equiv.swap_apply_of_ne_of_ne hi₀ hj.symm]
    exact Equiv.swap_apply_left _ _
  have hp1 : p i₁=j := by
    change e (Equiv.swap i₁ j' i₁)=j
    rw [Equiv.swap_apply_left]
    exact e.apply_symm_apply j
  let E : (Fin (k+2)→ν) ≃ (Fin (k+2)→ν) := Equiv.arrowCongr p (Equiv.refl ν)
  have he (x : Fin (k+2)→ν) (l : Fin (k+2)) : E x (p l)=x l := by
    change x (p.symm (p l))=x l
    rw [Equiv.symm_apply_apply]
  have H :
      (∑ x∈Finset.univ.filter (fun x : Fin (k+2)→ν => x i=x j),∏ l,b (x l)) =
        ∑ x∈Finset.univ.filter (fun x : Fin (k+2)→ν => x 0=x i₁),∏ l,b (x l) := by
    symm
    apply Finset.sum_equiv E
    · intro x
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      rw [←hp0,←hp1,he,he]
    · intro x _
      exact Fintype.prod_equiv p _ _ (fun j => by rw [he])
  rw [H]
  exact repeated_first_two_mass_bound _ _ _ hb hδ

theorem distinct_tuple_product_mass_lower {ν : Type*} [Fintype ν] [Nonempty ν]
    (k : ℕ) (b : ν→ℝ) (δ : ℝ) (hb : ∀ i,0≤b i) (hδ : ∀ i,b i≤δ) :
    (∑ y,b y)^(k+2) - ((k+2:ℕ):ℝ)^2*δ*(∑ y,b y)^(k+1) ≤
      ∑ x∈Finset.univ.filter (fun x : Fin (k+2)→ν => Function.Injective x),∏ l,b (x l) := by
  classical
  let T := Finset.univ.filter (fun x : Fin (k+2)→ν => ¬Function.Injective x)
  let R : Finset (Fin (k+2)×Fin (k+2)) := Finset.univ.filter (fun p => p.1≠p.2)
  let V (p : Fin (k+2)×Fin (k+2)) := Finset.univ.filter (fun x : Fin (k+2)→ν => x p.1=x p.2)
  have Hcov (t : Fin (k+2)→ν) (ht : t∈T) : ∃ p∈R,t∈V p := by
    have h := (Finset.mem_filter.mp ht).2
    rw [Function.Injective] at h
    push Not at h
    obtain ⟨i,j,he,hn⟩ := h
    exact ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩
  have H := finite_cover_sum_le_sum_sums R V T Hcov (fun x => ∏ i,b (x i))
    (fun x => Finset.prod_nonneg (fun _ _ => hb _))
  have HH : (∑ i∈R,∑ x∈V i,∏ j,b (x j)) ≤ R.card*(δ*(∑ y,b y)^(k+1)) := by
    rw [←nsmul_eq_mul,←Finset.sum_const]
    apply Finset.sum_le_sum
    intro p hp
    exact repeated_two_positions_mass_bound k b δ hb hδ p.1 p.2 (Finset.mem_filter.mp hp).2
  have HR : (R.card:ℝ)≤((k+2:ℕ):ℝ)^2 := by
    exact_mod_cast (show R.card≤(k+2)^2 by
      have e := Finset.card_filter_le (Finset.univ : Finset (Fin (k+2)×Fin (k+2))) (fun p => p.1≠p.2)
      simpa [R,Fintype.card_prod,pow_two] using e)
  have hnn : 0≤δ := (hb (Classical.choice (inferInstance : Nonempty ν))).trans (hδ (Classical.choice inferInstance))
  have HC := (H.trans HH).trans (mul_le_mul_of_nonneg_right HR
    (mul_nonneg hnn (pow_nonneg (Finset.sum_nonneg (fun i _ => hb i)) _)))
  rw [Fintype.sum_pow,←Finset.sum_filter_add_sum_filter_not
    (s:=Finset.univ) (p:=fun x : Fin (k+2)→ν => Function.Injective x)]
  change _ + (∑ x∈T,∏ j,b (x j)) - _ ≤ _
  linarith only [HC, show (((k+2:ℕ):ℝ)^2*δ)*(∑ y,b y)^(k+1) =
    ((k+2:ℕ):ℝ)^2*(δ*(∑ y,b y)^(k+1)) by ring]

#print axioms distinct_tuple_product_mass_lower
end KiwiLean.P3a
