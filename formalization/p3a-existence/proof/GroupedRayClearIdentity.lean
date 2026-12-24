import GroupedRayRegularity

namespace KiwiLean.P3a
open MvPowerSeries
open scoped BigOperators Classical

theorem clear_grouped_series_denominators {σ ι : Type*} [DecidableEq ι] (I : Finset ι)
    (W P E₀ : MvPolynomial σ ℤ) (N D : ι→MvPolynomial σ ℤ)
    (G : ι→MvPowerSeries σ ℤ)
    (hG : ∀ i∈I,((D i:MvPolynomial σ ℤ):MvPowerSeries σ ℤ)*G i=N i)
    (he : (W:MvPowerSeries σ ℤ)*((E₀:MvPowerSeries σ ℤ)+∑ i∈I,G i)=P) :
    W*(E₀*(∏ k∈I,D k)+(∑ j∈I,N j*(∏ k∈I.erase j,D k)))=P*(∏ k∈I,D k) := by
  classical
  let f : MvPolynomial σ ℤ →+* MvPowerSeries σ ℤ := MvPolynomial.coeToMvPowerSeries.ringHom
  apply MvPolynomial.coe_injective (R:=ℤ)
  change f _=f _
  simp only [map_mul,map_add,map_prod,map_sum]
  have H (j : ι) (hj : j∈I) :
      G j*(∏ k∈I,f (D k))=f (N j)*(∏ k∈I.erase j,f (D k)) := by
    have hh : f (D j)*G j=f (N j) := hG j hj
    rw [←hh,←Finset.prod_erase_mul _ _ hj]
    ring
  change f W*(f E₀+(∑ i∈I,G i))=f P at he
  rw [←he,mul_assoc,add_mul,Finset.sum_mul]
  congr 2
  exact (Finset.sum_congr rfl H).symm

#print axioms clear_grouped_series_denominators
end KiwiLean.P3a
