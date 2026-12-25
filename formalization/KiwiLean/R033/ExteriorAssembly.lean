import KiwiLean.R033.IndependentWindows
import KiwiLean.R033.ExteriorOU
/-! Restoring the omitted infinite noise tail is exact, not an
approximation to covariance: K_[0,R](s,t) + d_s d_t K_sech(s,t) = K_sech.
This gives a probability inequality on the true joint sampled laws. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.Gauss
open scoped ENNReal Topology ProbabilityTheory

theorem addition_orthant {ι:Type}[Fintype ι]{μ ν ξ:Measure (ι→ℝ)}
    {A B C:ι→ι→ℝ}(p:Centered μ A)(q:Centered ν B)(r:Centered ξ C)
    (diag:∀i,A i i+B i i=C i i)(upper:∀i j,A i j+B i j≤C i j)(a b:ι→ℝ):
    Orthant id μ a*Orthant id ν b≤Orthant id ξ (fun i=>a i+b i):=by
  let _:=p.law.isProbabilityMeasure
  let _:=q.law.isProbabilityMeasure
  let _:=r.law.isProbabilityMeasure
  have H:=p.mix q 1 1
  simp only [one_pow,one_mul] at H
  have S:=slepian_barrier H r diag upper (fun i=>a i+b i)
  rw [←orthant_law (p.mix_law q 1 1).aemeasurable] at S
  apply le_trans _ S
  rw [Orthant,Orthant,←measureReal_prod_prod]
  apply measureReal_mono ?_ (measure_ne_top (μ.prod ν) _)
  rintro ⟨x,y⟩ ⟨h,g⟩ i
  simp only [combine_apply,one_mul]
  exact add_le_add (h i) (g i)

theorem stationary_split_gram {R:ℝ}(r0:0<R)(s t:ℝ):
    windowKernel 0 R s t+exteriorWeight (log R) s*exteriorWeight (log R) t*stationary s t=
      stationary s t:=by
  have E(x:ℝ):exp (log R-x)=R*exp (-x):=by rw [sub_eq_add_neg,exp_add,exp_log r0]
  have F:exteriorWeight (log R) s*exteriorWeight (log R) t=exp (-(decay s t)*R):=by
    simp only [exteriorWeight,E,←exp_add];congr 1;unfold decay;ring
  rw [F];simp only [windowKernel,mul_zero,exp_zero];ring

theorem stationary_add_tail {R:ℝ}(r0:0<R)(L:PathLaw stationary)(U:PathLaw (windowKernel 0 R))
    {ι:Type}[Fintype ι](t:ι→ℝ)(a b:ι→ℝ):
    Orthant (fun z i=>U.X (t i) z) U.μ a*
    Orthant (fun z i=>exteriorWeight (log R) (t i)*L.X (t i) z) L.μ b ≤
    Orthant (fun z i=>L.X (t i) z) L.μ (fun i=>a i+b i):=by
  let σ:=exteriorWeight (log R)
  have S:=addition_orthant (U.grid t) (L.scaled σ t) (L.grid t)
      (fun i=>stationary_split_gram r0 _ _) (fun i j=>(stationary_split_gram r0 _ _).le) a b
  rw [←orthant_law (gaussian_grid U.gaussian t).aemeasurable,
      ←orthant_law (Measurable.of_eval (fun i=>(L.meas (t i)).const_mul (σ (t i)))).aemeasurable,
      ←orthant_law (gaussian_grid L.gaussian t).aemeasurable] at S
  exact S

theorem adjacent_windows_box {a b d:ℝ}(A:PathLaw (windowKernel a b))(Q:PathLaw (windowKernel b d))
    {ι:Type}[Fintype ι](t:ι→ℝ)(k:ι→ℝ):
    Orthant (fun z i=>A.X (t i) z) A.μ 0*Orthant (fun z i=>Q.X (t i) z) Q.μ k≤
      Orthant (fun z i=>(independentWindow A Q).X (t i) z) (independentWindow A Q).μ k:=by
  change A.μ.real _*Q.μ.real _≤(A.μ.prod Q.μ).real _
  rw [←measureReal_prod_prod]
  apply measureReal_mono ?_ (measure_ne_top (A.μ.prod Q.μ) _)
  rintro ⟨x,y⟩ ⟨l,r⟩ i
  exact (add_le_add (l i) (r i)).trans_eq (zero_add _)
#print axioms addition_orthant
#print axioms stationary_split_gram
#print axioms stationary_add_tail
end KiwiLean.R033
