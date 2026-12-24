import CrossPairMomentLower

namespace KiwiLean.P3a
open scoped BigOperators Classical

theorem repeated_first_two_mass {ν : Type*} [Fintype ν] (k : ℕ) (b : ν→ℝ) :
    (∑ x∈Finset.univ.filter (fun x : Fin (k+2)→ν => x 0=x (0:Fin (k+1)).succ),
      ∏ j,b (x j)) = (∑ y,(b y)^2) * (∑ y,b y)^k := by
  classical
  let T := Finset.univ.filter (fun x : Fin (k+2)→ν => x 0=x (0:Fin (k+1)).succ)
  let f (z : ν×(Fin k→ν)) : Fin (k+2)→ν := Fin.cons z.1 (Fin.cons z.1 z.2)
  have he : T=Finset.univ.image f := by
    ext x
    rw [Finset.mem_filter,Finset.mem_image]
    constructor
    · rintro ⟨_,hx⟩
      refine ⟨(x 0,fun j => x j.succ.succ),Finset.mem_univ _,?_⟩
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [f]
      · refine Fin.cases ?_ (fun l => ?_) j
        · simpa [f] using hx
        · simp [f]
    · rintro ⟨z,_,rfl⟩
      simp [f]
  have hf : Function.Injective f := by
    intro x y he
    apply Prod.ext
    · have h := congrFun he 0
      simpa [f] using h
    · funext j
      have h := congrFun he j.succ.succ
      simpa [f] using h
  change (∑ x∈T,∏ j,b (x j))=_
  rw [he,Finset.sum_image hf.injOn,Fintype.sum_prod_type]
  simp only [f,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
  calc
    _ = ∑ y, ∑ z : Fin k→ν,(b y)^2*(∏ j,b (z j)) := by
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro z _
      ring
    _ = _ := by
      simp only [←Finset.mul_sum,←Fintype.sum_pow,←Finset.sum_mul]

theorem repeated_first_two_mass_bound {ν : Type*} [Fintype ν] (k : ℕ) (b : ν→ℝ) (δ : ℝ)
    (hb : ∀ i,0≤b i) (hδ : ∀ i,b i≤δ) :
    (∑ x∈Finset.univ.filter (fun x : Fin (k+2)→ν => x 0=x (0:Fin (k+1)).succ),
      ∏ j,b (x j)) ≤ δ*(∑ y,b y)^(k+1) := by
  rw [repeated_first_two_mass]
  have H (i : ν) : (b i)^2≤δ*b i := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (hδ i) (hb i)
  have he (h : ℝ) : (δ*h)*h^k = δ*h^(k+1) := by rw [pow_succ]; ring
  calc
    _ ≤ (δ*∑ y,b y)*(∑ y,b y)^k :=
      mul_le_mul_of_nonneg_right (by rw [Finset.mul_sum]; exact Finset.sum_le_sum (fun i _ => H i))
        (pow_nonneg (Finset.sum_nonneg (fun i _ => hb i)) _)
    _ = _ := he _

#print axioms repeated_first_two_mass_bound
end KiwiLean.P3a
