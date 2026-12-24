import KiwiLean.R007.PhysicalGroupHighMoments
/-! An all-prefix integral can charge each completed row once, not once per cell. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open ProbabilityTheory MeasureTheory Filter Finset Real KiwiLean.R007.Moments
open scoped ENNReal MeasureTheory
theorem two_level_envelope {Ω:Type*} [MeasurableSpace Ω] (Q:Measure Ω)
    (m l p:ℕ)(U Vloc:ℝ)(M:Ω→ℝ) (mf:Measurable M) (Mpos:∀z,0≤M z)
    (S:Fin m→Ω→ℝ)(W:Fin m→Fin (l+1)→Ω→ℝ)
    (wi:∀z,∃g:Fin m,∃t:Fin (l+1),M z=|S g z+W g t z|)
    (IS:∀g,Integrable (fun z=>|S g z|^p) Q ∧ (∫z,|S g z|^p ∂Q)≤U)
    (IW:∀g t,Integrable (fun z=>|W g t z|^p) Q ∧ (∫z,|W g t z|^p ∂Q)≤Vloc):
    Integrable (fun z=>(M z)^p) Q ∧
     (∫z,(M z)^p ∂Q)≤2^p*((m:ℝ)*U+(m:ℝ)*((l:ℝ)+1)*Vloc):=by
  let E:=fun z:Ω=>∑g:Fin m,|S g z|^p
  let F:=fun z:Ω=>∑g:Fin m,∑u:Fin (l+1),|W g u z|^p
  have Fint(g:Fin m):Integrable (fun z=>∑u:Fin (l+1),|W g u z|^p) Q:=integrable_finsetSum _ (fun u _=>(IW g u).1)
  have IE:Integrable E Q:=integrable_finsetSum _ (fun g _=>(IS g).1)
  have IF:Integrable F Q:=integrable_finsetSum _ (fun g _=>Fint g)
  have EE:(∫z,E z ∂Q)≤(m:ℝ)*U:=by
    unfold E;rw [integral_finsetSum _ (fun g _=>(IS g).1)]
    calc _≤∑_g:Fin m,U:=sum_le_sum (fun g _=>(IS g).2)
         _=_:=by simp
  have FI(g:Fin m):(∫z,∑u:Fin (l+1),|W g u z|^p ∂Q)≤((l:ℝ)+1)*Vloc:=by
    rw [integral_finsetSum _ (fun u _=>(IW g u).1)]
    calc _≤∑_u:Fin (l+1),Vloc:=sum_le_sum (fun u _=>(IW g u).2)
         _=_:=by simp
  have FF:(∫z,F z ∂Q)≤(m:ℝ)*((l:ℝ)+1)*Vloc:=by
    unfold F;rw [integral_finsetSum _ (fun g _=>Fint g)]
    calc _≤∑_g:Fin m,((l:ℝ)+1)*Vloc:=sum_le_sum (fun g _=>FI g)
         _=_:=by simp [mul_assoc]
  have dom(z:Ω):(M z)^p≤2^p*(E z+F z):=by
    obtain ⟨g,t,e⟩:=wi z
    have ds:|S g z|^p≤E z:=single_le_sum (f:=fun a:Fin m=>|S a z|^p) (fun _ _=>by positivity) (mem_univ g)
    have dw:|W g t z|^p≤∑u:Fin (l+1),|W g u z|^p:=single_le_sum (f:=fun u:Fin (l+1)=>|W g u z|^p) (fun _ _=>by positivity) (mem_univ t)
    have dw':(∑u:Fin (l+1),|W g u z|^p)≤F z:=single_le_sum (f:=fun a:Fin m=>∑u:Fin (l+1),|W a u z|^p) (fun _ _=>sum_nonneg (fun _ _=>by positivity)) (mem_univ g)
    rw [e];exact (abs_add_upper _ _ p).trans (mul_le_mul_of_nonneg_left (add_le_add ds (dw.trans dw')) (by positivity))
  have FJ:Integrable (fun z=>(2:ℝ)^p*(E z+F z)) Q:=(IE.add IF).const_mul _
  have IJ:Integrable (fun z=>(M z)^p) Q:=FJ.mono' (mf.pow_const _).aestronglyMeasurable
    (ae_of_all _ (fun z=>by rw [Real.norm_of_nonneg (pow_nonneg (Mpos z) p)];exact dom z))
  refine ⟨IJ,(integral_mono IJ FJ dom).trans ?_⟩
  rw [integral_const_mul,integral_add IE IF]
  exact mul_le_mul_of_nonneg_left (add_le_add EE FF) (by positivity)
#print axioms two_level_envelope
end KiwiLean.R007.BlockFourier
