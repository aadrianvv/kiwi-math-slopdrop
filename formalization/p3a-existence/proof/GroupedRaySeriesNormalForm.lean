import GroupedRayRegularity

namespace KiwiLean.P3a
open MvPowerSeries
open scoped BigOperators Classical

/-- Group a finite ray series into the polynomial part and distinct primitive
directions, clearing each directional series with a single binomial. -/
theorem finite_raySeries_grouped {σ ι : Type*} [Fintype σ] (I : Finset ι)
    (w v : ι→σ→₀ℕ) (c : ι→ℤ) :
    ∃ (E₀ : MvPolynomial σ ℤ) (U : Finset (σ→₀ℕ)) (m : ℕ)
      (G : (σ→₀ℕ)→MvPowerSeries σ ℤ) (N : (σ→₀ℕ)→MvPolynomial σ ℤ),
      0<m ∧ (∀ u∈U,u≠0 ∧ Finset.univ.gcd (fun i => u i)=1) ∧
      (∑ i∈I,weightedEulerRay (w i) (v i) (c i)) =
        (E₀:MvPowerSeries σ ℤ)+∑ u∈U,G u ∧
      ∀ u∈U, (rayBinomial (m • u):MvPowerSeries σ ℤ)*G u=N u := by
  classical
  have H (i : ι) : ∃ (u : σ→₀ℕ) (d : ℕ), 0<d ∧ v i=d • u ∧
      (u=0 ∨ Finset.univ.gcd (fun j => u j)=1) := by
    by_cases h : v i=0
    · exact ⟨0,1,by decide,by simp [h],Or.inl rfl⟩
    · obtain ⟨u,n,hn,_,hv,hg⟩ := primitive_forward_ray (v i) h
      exact ⟨u,n,hn,hv,Or.inr hg⟩
  choose dir d hpos hv hpr using H
  let m := ∏ i∈I,d i
  have hm : 0<m := Finset.prod_pos (fun i _ => hpos i)
  let cell (u : σ→₀ℕ) := I.filter (fun i => dir i=u)
  let G (u : σ→₀ℕ) := ∑ i∈cell u,weightedEulerRay (w i) (v i) (c i)
  let E₀ : MvPolynomial σ ℤ := ∑ i∈cell 0,MvPolynomial.monomial (w i) (c i)
  let U := (I.image dir).erase 0
  let N (u : σ→₀ℕ) := ∑ i∈cell u,rayFiniteNumerator (w i) (v i) (c i) (m/d i)
  refine ⟨E₀,U,m,G,N,hm,?_,?_,?_⟩
  · intro u hu
    obtain ⟨hn,hi⟩ := Finset.mem_erase.mp hu
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hi
    exact ⟨hn,(hpr i).resolve_left hn⟩
  · have H : ∑ u∈I.image dir,G u = ∑ i∈I,weightedEulerRay (w i) (v i) (c i) := by
      unfold G cell
      rw [Finset.sum_fiberwise_eq_sum_filter]
      rw [Finset.filter_eq_self.mpr (fun i hi => Finset.mem_image_of_mem dir hi)]
    have hzero : (E₀:MvPowerSeries σ ℤ)=G 0 := by
      change (MvPolynomial.coeToMvPowerSeries.ringHom : MvPolynomial σ ℤ →+* MvPowerSeries σ ℤ) _=_
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have h := (Finset.mem_filter.mp hi).2
      have he : v i=0 := by rw [hv,h,nsmul_zero]
      rw [weightedEulerRay,ite_eq_left he]
      exact MvPolynomial.coe_monomial _ _
    rw [←H,hzero,add_comm]
    by_cases h : 0∈I.image dir
    · exact (Finset.sum_erase_add _ _ h).symm
    · dsimp only [U]
      rw [Finset.erase_eq_of_notMem h]
      have hcell : cell 0=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun i hi =>
        h (Finset.mem_image.mpr ⟨i,(Finset.mem_filter.mp hi).1,(Finset.mem_filter.mp hi).2⟩))
      simp [G,hcell]
  · intro u hu
    apply raySeries_group_clear
    · intro i hi
      have hn := Finset.ne_of_mem_erase hu
      have he := (Finset.mem_filter.mp hi).2
      rw [hv i,he]
      intro h
      obtain ⟨j,hj⟩ := Finsupp.support_nonempty_iff.mpr hn
      have H := DFunLike.congr_fun h j
      exact (Nat.mul_ne_zero (hpos i).ne' (Finsupp.mem_support_iff.mp hj)) (by
        simpa [Finsupp.smul_apply] using H)
    · intro i hi
      obtain ⟨hiI,he⟩ := Finset.mem_filter.mp hi
      rw [hv i,he,smul_smul,Nat.div_mul_cancel (Finset.dvd_prod_of_mem d hiI)]

#print axioms finite_raySeries_grouped
end KiwiLean.P3a
