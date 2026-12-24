import RationalShearLeading
namespace KiwiLean.P3a
open MvPolynomial
open scoped BigOperators

theorem homogeneous_eval_axis_scale {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ ℚ) (d : ℕ) (hP : P.IsHomogeneous d)
    (a : ℚ) (v : σ→ℚ) :
    eval (fun i => a*v i) P = a^d * eval v P := by
  classical
  have hL := congrArg (eval (fun i => a*v i)) P.as_sum
  have hR := congrArg (eval v) P.as_sum
  rw [map_sum] at hL hR
  rw [hL,hR,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  have hd : u.degree=d := by
    by_contra ht
    exact (mem_support_iff.mp hu) (hP.coeff_eq_zero ht)
  rw [eval_monomial,eval_monomial]
  have H (s : σ→ℚ) : u.prod (fun i n => s i^n) = ∏ i,s i^u i :=
    Finsupp.prod_of_support_subset (s:=Finset.univ) u (Finset.subset_univ _) _
      (fun i _ => pow_zero (s i))
  rw [H,H]
  simp only [mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,←Finsupp.degree_eq_sum,hd]
  ring

theorem highestHomogeneous_nonzero {σ : Type*} (P : MvPolynomial σ ℚ) (hP : P≠0) :
    homogeneousComponent P.totalDegree P ≠ 0 := by
  classical
  have hn : P.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr
    (fun h => hP (support_eq_empty.mp h))
  obtain ⟨a,ha,hd⟩ := Finset.exists_mem_eq_sup P.support hn (fun a => a.degree)
  have he : a.degree=P.totalDegree := hd.symm
  intro H
  have h := congrArg (fun Q : MvPolynomial σ ℚ => Q.coeff a) H
  rw [coeff_homogeneousComponent,ite_eq_left he] at h
  change P.coeff a = (0 : MvPolynomial σ ℚ).coeff a at h
  simp at h
  exact (mem_support_iff.mp ha) h

/-- An invertible rational axis shear makes the leading slice
coefficient a nonzero constant. -/
theorem exists_rational_shear_constant_leading {σ : Type*} [Fintype σ]
    (P : MvPolynomial (Option σ) ℚ) (hP : P≠0) :
    ∃ (u : σ→ℚ) (c : ℚ), c≠0 ∧
      (optionEquivLeft ℚ σ (axisShear u P)).leadingCoeff=C c := by
  classical
  let d := P.totalDegree
  let T := homogeneousComponent d P
  have hT : T≠0 := highestHomogeneous_nonzero P hP
  let S : Option σ→Set ℚ := fun _ => Set.univ \ {0}
  have hS (i : Option σ) : (S i).Infinite := Set.infinite_univ.sdiff (Set.finite_singleton _)
  obtain ⟨v,hv,hvT⟩ : ∃ v∈Set.pi Set.univ S, eval v T≠0 := by
    by_contra! h
    apply hT
    exact MvPolynomial.funext_set S hS (fun x hx => by rw [h x hx,map_zero])
  have hv0 (i : Option σ) : v i≠0 := by
    have H := hv i (Set.mem_univ _)
    simpa [S] using H
  let u (i : σ) := (v none)⁻¹*v (some i)
  have hu (i : σ) : u i≠0 := mul_ne_zero (inv_ne_zero (hv0 none)) (hv0 (some i))
  have he : axisSlope u = fun o => (v none)⁻¹*v o := by
    funext o
    cases o with
    | none => exact (inv_mul_cancel₀ (hv0 none)).symm
    | some i => rfl
  let c := eval (axisSlope u) T
  have hc : c≠0 := by
    dsimp only [c]
    rw [he,homogeneous_eval_axis_scale T d (homogeneousComponent_isHomogeneous d P)]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (hv0 none))) hvT
  have hcP : (axisSlice u P).coeff d=C c := axisSlice_top_coefficient u hu P
  have hdeg : (axisSlice u P).natDegree=d := by
    apply le_antisymm (axisSlice_natDegree_le u hu P)
    apply Polynomial.le_natDegree_of_ne_zero
    rw [hcP]
    exact MvPolynomial.C_ne_zero.mpr hc
  refine ⟨u,c,hc,?_⟩
  change (axisSlice u P).leadingCoeff=C c
  rw [←Polynomial.coeff_natDegree,hdeg,hcP]

#print axioms exists_rational_shear_constant_leading
end KiwiLean.P3a
