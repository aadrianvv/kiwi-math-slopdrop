import KiwiLean.R404.Dec24GPSL2Diagonal

/-! Exact rate for the near/off-diagonal summation. A negative
covariance never forces an absolute-value estimate near the diagonal.
All constants are independent of mesh and number of pairs. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Real KiwiLean.R398.Arm Pivotal
open scoped BigOperators Classical

theorem lattice_small_kernel_sum (W : Finset Site) (G : Site→Site→ℝ) (f : Site→ℝ)
    (fnn : ∀z∈W,0≤f z) (fone : ∀z∈W,f z≤1) {L S : ℕ} {N E : ℝ} (np : 0≤N) (ep : 0≤E)
    (scope : ∀x∈W,∀y∈W,latticeDist x y≤S)
    (near : ∀x∈W,∀y∈W,latticeDist x y≤L→G x y≤N*(1+(latticeDist x y:ℝ))^(-(2*armExponent)))
    (far : ∀x∈W,∀y∈W,L<latticeDist x y→G x y≤E*(1+(latticeDist x y:ℝ))^(-(2*armExponent))) :
    (∑x∈W,∑y∈W,(f x*f y)*G x y)≤
       (W.card:ℝ)*8*(N*((L:ℝ)+1)^(2-2*armExponent)+E*((S:ℝ)+1)^(2-2*armExponent)) := by
  let k:=fun x y=>(1+(latticeDist x y:ℝ))^(-(2*armExponent))
  have k0 x y : 0≤k x y:=Real.rpow_nonneg (by positivity) _
  have row x (hx:x∈W) :
      ∑y∈W,(f x*f y)*G x y≤8*(N*((L:ℝ)+1)^(2-2*armExponent)+E*((S:ℝ)+1)^(2-2*armExponent)) := by
    let V:=W.filter (fun y=>latticeDist x y≤L)
    have small:=lattice_decay_sum_le V x L (fun _ hy=>(Finset.mem_filter.mp hy).2)
    have full:=lattice_decay_sum_le W x S (scope x hx)
    have one y (hy:y∈W) : (f x*f y)*G x y≤
        (if latticeDist x y≤L then N*k x y else 0)+E*k x y := by
      have m0:=mul_nonneg (fnn x hx) (fnn y hy)
      have m1 : f x * f y ≤ 1 := (mul_le_of_le_one_left (fnn y hy) (fone x hx)).trans (fone y hy)
      by_cases h:latticeDist x y≤L
      · simp only [h, ↓reduceIte]
        apply le_trans (mul_le_mul_of_nonneg_left (near x hx y hy h) m0)
        exact (mul_le_of_le_one_left (mul_nonneg np (k0 _ _)) m1).trans
          (le_add_of_nonneg_right (mul_nonneg ep (k0 _ _)))
      · simp only [h, ↓reduceIte, zero_add]
        exact (mul_le_mul_of_nonneg_left (far x hx y hy (lt_of_not_ge h)) m0).trans
          (mul_le_of_le_one_left (mul_nonneg ep (k0 _ _)) m1)
    calc _ ≤ ∑y∈W,((if latticeDist x y≤L then N*k x y else 0)+E*k x y) := Finset.sum_le_sum one
         _ = N*(∑y∈V,k x y)+E*(∑y∈W,k x y) := by
            rw [Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum];congr 1
            exact (Finset.sum_filter _ _).symm
         _ ≤ N*(8*((L:ℝ)+1)^(2-2*armExponent))+E*(8*((S:ℝ)+1)^(2-2*armExponent)) :=
            add_le_add (mul_le_mul_of_nonneg_left small np) (mul_le_mul_of_nonneg_left full ep)
         _ = _ := by ring
  exact (Finset.sum_le_sum row).trans_eq (by simp only [Finset.sum_const,nsmul_eq_mul];ring)

theorem normalized_lattice_small_kernel_sum (W : Finset Site) (G : Site→Site→ℝ) (f : Site→ℝ)
    (fnn : ∀z∈W,0≤f z) (fone : ∀z∈W,f z≤1) {L S : ℕ} {N E R δ T : ℝ}
    (np : 0≤N) (ep : 0≤E) (rp : 0<R) (dp : 0≤δ) (tp : 0≤T)
    (small : (L:ℝ)+1≤δ*R) (bound : (S:ℝ)+1≤T*R)
    (scope : ∀x∈W,∀y∈W,latticeDist x y≤S)
    (near : ∀x∈W,∀y∈W,latticeDist x y≤L→G x y≤N*(1+(latticeDist x y:ℝ))^(-(2*armExponent)))
    (far : ∀x∈W,∀y∈W,L<latticeDist x y→G x y≤E*(1+(latticeDist x y:ℝ))^(-(2*armExponent))) :
    (R^(-volumeExponent))^2*(∑x∈W,∑y∈W,(f x*f y)*G x y)≤
       (W.card:ℝ)/R^2*8*(N*δ^(2-2*armExponent)+E*T^(2-2*armExponent)) := by
  let s:=2-2*armExponent
  have sp : 0≤s:=by norm_num [s,armExponent]
  have low:=Real.rpow_le_rpow (by positivity : 0≤(L:ℝ)+1) small sp
  have top:=Real.rpow_le_rpow (by positivity : 0≤(S:ℝ)+1) bound sp
  rw [Real.mul_rpow dp rp.le] at low
  rw [Real.mul_rpow tp rp.le] at top
  have id : R^(-volumeExponent)*R^(-volumeExponent)*R^s=1/R^2 := by
    rw [←Real.rpow_add rp,←Real.rpow_add rp,show -volumeExponent + -volumeExponent + s=-(2:ℝ) by
      norm_num [s,volumeExponent,armExponent],Real.rpow_neg rp.le,Real.rpow_two,one_div]
  have v := lattice_small_kernel_sum W G f fnn fone np ep scope near far
  have w := add_le_add (mul_le_mul_of_nonneg_left low np) (mul_le_mul_of_nonneg_left top ep)
  have w' := mul_le_mul_of_nonneg_left w (show 0≤(W.card:ℝ)*8 by positivity)
  have J := mul_le_mul_of_nonneg_left (v.trans w') (sq_nonneg (R^(-volumeExponent)))
  apply J.trans_eq
  calc _ = (W.card:ℝ)*8*(N*δ^s+E*T^s)*(R^(-volumeExponent)*R^(-volumeExponent)*R^s) := by ring
       _ = _ := by rw [id];ring

#print axioms normalized_lattice_small_kernel_sum
end KiwiLean.R404.Triangular.RecordCross
end
