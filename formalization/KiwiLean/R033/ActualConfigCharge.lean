import KiwiLean.R033.MarkedLevels
/-! The precise estimate for one full configuration of exceptionally
large errors in the rare-event transfer. The unselected blocks may be
represented by an arbitrary probability factor; the selected original
marks need not be independent after the path is conditioned to survive.
All costs here multiply ordinary moments of the original marks. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset
open scoped ENNReal MeasureTheory
theorem actual_config_charge {ι Y W:Type} [Fintype ι] [MeasurableSpace Y] [MeasurableSpace W]
    (ν:ι→Measure Y)[∀i,IsProbabilityMeasure (ν i)](μ:Measure W)[IsProbabilityMeasure μ]
    {p q:ℝ}(conj:p.HolderConjugate q){a c Z:ℝ}(a0:0≤a)(c0:0<c)(zp:0<Z)
    (w e:ι→Y→ℝ)(mw:∀i,Measurable (w i))(wn:∀i x,0≤w i x)
    (iq:∀i,Integrable (fun x=>w i x^q) (ν i))
    (I:∀i,Integrable (fun x=>e i x^2) (ν i))
    (v y:ι→ℝ)(vp:∀i,0<v i)(y1:∀i,1≤y i)(E:ι→Set Y)(me:∀i,MeasurableSet (E i))
    (large:∀i,∀x∈E i,y i*v i≤e i x)
    (A B:Set ((ι→Y)×W))(ma:MeasurableSet A)(incl:B⊆A∩Prod.fst ⁻¹' (Set.pi univ E))
    (dom:∀z,μ.real (Prod.mk z ⁻¹' A)≤((Measure.pi ν).prod μ).real A *∏i,w i (z i))
    (cost:((Measure.pi ν).prod μ).real A≤Z*(∏i,c*(1+2*y i*v i)^a)):
    ((Measure.pi ν).prod μ).real B ≤ Z*∏i,c*(∫x,w i x^q ∂ν i)^(1/q)*
      (1+2*v i)^a*((∫x,e i x^2 ∂ν i)/(v i)^2)^(1/p)*(y i)^(a-2*(1/p)):=by
  let L:=fun i=>∫x,e i x^2 ∂ν i
  let M:=fun i=>(∫x,w i x^q ∂ν i)^(1/q)
  let C:=fun i=>c*(1+2*y i*v i)^a
  have lp(i):0≤L i:=integral_nonneg (fun _=>sq_nonneg _)
  have mp(i):0≤M i:=Real.rpow_nonneg (integral_nonneg (fun x=>Real.rpow_nonneg (wn i x) _)) _
  have yp(i):0<y i:=zero_lt_one.trans_le (y1 i)
  have cp(i):0<C i:=mul_pos c0 (Real.rpow_pos_of_pos (by have:=yp i;have:=vp i;positivity) _)
  have allp:0<Z*∏i,C i:=mul_pos zp (Finset.prod_pos (fun i _=>cp i))
  have D(z):μ.real (Prod.mk z ⁻¹' A)≤(Z*∏i,C i)*(∏i,w i (z i)):=
    (dom z).trans (mul_le_mul_of_nonneg_right cost (Finset.prod_nonneg (fun i _=>wn i _)))
  have P:=restricted_product_holder ν μ conj w mw wn iq ma _ allp D E me
  have H:=((div_le_iff₀ allp).mp P)
  have ev(i):(ν i).real (E i)≤L i/(y i*v i)^2:=
    level_square_markov (ν i) (e i) (I i) (me i) (mul_pos (yp i) (vp i)) (large i)
  have one(i): C i*((ν i).real (E i)^(1/p)*M i)≤
      c*M i*(1+2*v i)^a*(L i/(v i)^2)^(1/p)*(y i)^(a-2*(1/p)):=by
    have r0:0≤1/p:=(one_div_pos.mpr conj.left_pos).le
    have h:=(Real.rpow_le_rpow measureReal_nonneg (ev i) r0)
    have m:=marked_level_factor (vp i) (y1 i) (lp i) a0 (r:=1/p)
    dsimp only [C]
    calc
      _ = (c*M i)*((1+2*y i*v i)^a*(ν i).real (E i)^(1/p)):=by ring
      _ ≤ (c*M i)*((1+2*y i*v i)^a*(L i/(y i*v i)^2)^(1/p)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (by have:=yp i; have:=vp i;positivity) _)) (mul_nonneg c0.le (mp i))
      _ ≤ (c*M i)*((1+2*v i)^a*(L i/(v i)^2)^(1/p)*(y i)^(a-2*(1/p))):=
        mul_le_mul_of_nonneg_left m (mul_nonneg c0.le (mp i))
      _ = _:=by ring
  calc
    _ ≤ _:=measureReal_mono incl
    _ ≤ (∏i,(ν i).real (E i)^(1/p)*M i)*(Z*∏i,C i):=H
    _ = Z*∏i,C i*((ν i).real (E i)^(1/p)*M i):=by simp only [Finset.prod_mul_distrib];ring
    _ ≤ _:=mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun i _=>mul_nonneg (cp i).le
          (mul_nonneg (Real.rpow_nonneg measureReal_nonneg _) (mp i))) (fun i _=>one i)) zp.le
#print axioms actual_config_charge
end KiwiLean.R033
