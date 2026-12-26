import KiwiLean.R007.GeometricFiniteFourth
import KiwiLean.R007.HeterogeneousFourth
import KiwiLean.R007.UniformWingMoments
/-! An actual non-iid geometrical chunk has fourth moment bounded
independently of its number of letters after variance normalization. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open ProbabilityTheory MeasureTheory Filter Finset Real KiwiLean.R033

theorem physical_geometric_fourth (h:ℕ→ℝ) (hp:∀j,0<h j) (s:ℝ) (sp:0<s) (d:ℕ):
    let p:=fun j=>expSuccess (h j) (hp j)
    let w:=fun j=>h j/s
    (∫x,x^4 ∂arraySumLaw (fun j=>letterLaw (p j) (w j)) d)≤
      (d:ℝ)*(25/s^4)+3*(∑j:Fin d,(letterVariance (p j.val) (w j.val):ℝ))^2 := by
  intro p w
  let G(i:Fin d):Measure ℕ:=geometricMeasure (p i.val)
  let A:=Measure.pi G
  let f(i:Fin d)(x:ℕ):ℝ:=w i.val*centeredGeo (p i.val) x
  let X(i:Fin d)(z:Fin d→ℕ):ℝ:=f i (z i)
  have I:iIndepFun X A:=iIndepFun_pi (μ:=G) (X:=f) fun i=>(measurable_of_countable _).aemeasurable
  have E(i:Fin d):MeasurePreserving (Function.eval i) A (G i):=measurePreserving_eval G i
  have H (i:Fin d):HasLaw (X i) (letterLaw (p i.val) (w i.val)) A:=
    (hasLaw_map (measurable_of_countable (f i)).aemeasurable).fun_comp (E i).hasLaw
  have P:=physical_letter_statistic p w d
  let v(i:Fin d):ℝ:=(letterVariance (p i.val) (w i.val):ℝ)
  have m (i:Fin d):=letter_moments (p i.val) (expSuccess_ne _ _) (w i.val)
  have V (i:Fin d):(∫z,X i z^2 ∂A)=v i:= ((H i).integral_comp (f:=fun x:ℝ=>x^2) (by fun_prop)).trans (m i).2.2.2.2.1
  have L (i:Fin d):MemLp (X i) 4 A:=(geometric_letter_fourth _ (expSuccess_ne _ _) _).comp_measurePreserving (E i)
  have B (i:Fin d):(∫z,X i z^4 ∂A)≤25/s^4:=by
    let j:=i.val
    have eq (z:Fin d→ℕ):X i z^4=(1/s^4)*((h j*centeredGeo (p j) (z i))^4):=by
      dsimp [X,f,w,j];ring
    simp_rw [eq]
    rw [integral_const_mul]
    have F:=((E i).hasLaw.integral_comp (f:=fun z:ℕ=>(h j*centeredGeo (p j) z)^4)
      (measurable_of_countable _).aestronglyMeasurable)
    change (∫z,(h j*centeredGeo (p j) (z i))^4 ∂A)=_ at F
    rw [F]
    have U:=uniform_scaled_geom_moment (h j) (hp j) 4
    simp only [(show Even (4:ℕ) by decide).pow_abs] at U
    norm_num at U
    have bound:(∫z,(h j*centeredGeo (p j) z)^4 ∂G i)≤25:=U
    calc (1/s^4)*(∫z,(h j*centeredGeo (p j) z)^4 ∂G i)≤(1/s^4)*25:=mul_le_mul_of_nonneg_left bound (by positivity)
         _=25/s^4:=by ring
  have K:=Moments.finite_fourth_bound I (fun i=>measurable_of_countable _) L
    (fun i=>(H i).integral_eq.trans (m i).2.2.2.1) univ
  simp_rw [V] at K
  have T:=sum_le_sum (s:=univ) (fun (i:Fin d) _=>B i)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at T
  have C:=P.hasLaw.integral_comp (f:=fun x:ℝ=>x^4) (by fun_prop)
  change (∫z,(∑j:Fin d,X j z)^4 ∂A)=_ at C
  rw [←C]
  exact K.trans (add_le_add T (le_refl _))

#print axioms physical_geometric_fourth
end KiwiLean.R007.BlockFourier
