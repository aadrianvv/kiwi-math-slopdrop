import KiwiLean.R007.DyadicBoundaryMoments
import KiwiLean.R007.PhysicalLetterLaw
/-! Place the all-even-order convolution bound on the ORIGINAL
joint realization of the independent (not identical) chunk errors.
The complete-path coupling within any one chunk may be arbitrary. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Moments
open MeasureTheory ProbabilityTheory Filter Real Finset KiwiLean.R033 KiwiLean.R007.BlockFourier
open scoped ENNReal MeasureTheory ProbabilityTheory

theorem realised_boundary_price {Ω:Type*} [MeasurableSpace Ω] {P:Measure Ω} [IsProbabilityMeasure P]
    {m:ℕ}(D:Fin m→Ω→ℝ)(md:∀i,Measurable (D i))(ind:iIndepFun D P)
    (p:ℕ)(four:4≤p)(ev:Even p)(K A V B:ℝ)(K1:1≤K)(V0:0≤V)(B0:0≤B)
    (center:∀i,(∫w,D i w ∂P)=0) (int:∀i,Integrable (fun w=>|D i w|^p) P)
    (bound:(m:ℝ)≤A*K^48)
    (var:∀i,(∫w,D i w^2 ∂P)≤V*K^46)
    (high:∀i,(∫w,|D i w|^p ∂P)≤B*K^(24*p))
    (t:ℕ)(ht:t≤m):
    let S:=fun w=>∑j:Fin t,D (j.castLE ht) w
    Integrable (fun w=>|S w|^p) P ∧
      (∫w,|S w|^p ∂P)≤(K^47)^p*exp (2^p*A*(V+B)):=by
  intro S
  let s:=K^47
  have sp:0<s:=pow_pos (zero_lt_one.trans_le K1) _
  let f:=fun (i:ℕ)=>if h:i<m then D ⟨i,h⟩ else fun _:Ω=>(0:ℝ)
  have f_i(i:Fin m):f i.val=D i:=by simp [f,i.isLt]
  have mf(i:ℕ):Measurable (f i):=by unfold f;split;exact md _;exact measurable_const
  let ν:=fun i:ℕ=>P.map (f i)
  let (i:ℕ):IsProbabilityMeasure (ν i):=(Measure.isProbabilityMeasure_map_iff (mf i).aemeasurable).mpr inferInstance
  have law (i:ℕ):HasLaw (f i) (ν i) P:=hasLaw_map (mf i).aemeasurable
  have eqM (i r:ℕ):moment (ν i) r=∫w,|f i w|^r ∂P:=
    ((law i).integral_comp (f:=fun x:ℝ=>|x|^r) (by fun_prop)).symm
  have cz(i:ℕ):(∫x,x ∂ν i)=0:=by
    have H:(∫x,x ∂ν i)=∫w,f i w ∂P:=((law i).integral_comp (f:=id) measurable_id.aestronglyMeasurable).symm
    rw [H]
    by_cases h:i<m
    · simpa only [f,dite_eq_left h] using center ⟨i,h⟩
    · simp [f,h]
  have ci(i:ℕ):Integrable (fun x:ℝ=>|x|^p) (ν i):=by
    apply (integrable_map_measure (by fun_prop : AEStronglyMeasurable (fun x:ℝ=>|x|^p) (ν i)) (mf i).aemeasurable).mpr
    by_cases h:i<m
    · simpa only [Function.comp_def,f,dite_eq_left h] using int ⟨i,h⟩
    · simp [Function.comp_def,f,h]
  have cv(i:ℕ)(hi:i∈range m):moment (ν i) 2≤V*K^46:=by
    rw [eqM]
    simpa only [f,dite_eq_left (mem_range.mp hi),sq_abs] using var ⟨i,mem_range.mp hi⟩
  have cm(i:ℕ)(hi:i∈range m):moment (ν i) p≤B*K^(24*p):=by
    rw [eqM]
    simpa only [f,dite_eq_left (mem_range.mp hi)] using high ⟨i,mem_range.mp hi⟩
  let ξ:=fun i:ℕ=>scaledLaw (ν i) s
  have cost:=normalized_boundary_moment ν p four ev K A V B K1 V0 B0 cz ci m bound cv cm t ht
  let X:=fun (j:Fin t) (w:Ω)=>D (j.castLE ht) w/s
  have MX(j:Fin t):Measurable (X j):=(md _).div_const _
  have IX:iIndepFun X P:=(ind.precomp (g:=Fin.castLE ht) (Fin.castLE_injective ht)).comp
    (fun _ x=>x/s) (fun _=>measurable_id.div_const _)
  have LX (j:Fin t):HasLaw (X j) (ξ j.val) P:=by
    have H:HasLaw (D (j.castLE ht)) (ν j.val) P:=by
      have U:=law j.val
      rw [show f j.val=D (j.castLE ht) from f_i (j.castLE ht)] at U
      exact U
    exact (hasLaw_map (P:=ν j.val) (measurable_id.div_const s).aemeasurable).fun_comp H
  have LS:HasLaw (fun w=>S w/s) (arraySumLaw ξ t) P:=by
    apply (finite_mixed_sum_law X ξ IX MX LX).congr
    filter_upwards with w
    simp only [Finset.sum_apply,X,S,Finset.sum_div]
  have Raw(w:Ω):|S w|^p=s^p*|S w/s|^p:=by
    rw [abs_div,abs_of_pos sp,div_pow];field_simp [sp.ne']
  have ms:Measurable (fun x:ℝ=>|x|^p):=by fun_prop
  have gi:Integrable (fun w=>|S w/s|^p) P:=LS.integrable_comp (f:=fun x:ℝ=>|x|^p)
    (row_abs_int ξ p (fun i=>scaled_integrable (ν i) s sp p (ci i)) t)
  have same:(∫w,|S w/s|^p ∂P)=moment (arraySumLaw ξ t) p:=LS.integral_comp ms.aestronglyMeasurable
  simp_rw [Raw];refine ⟨gi.const_mul _,?_⟩
  rw [integral_const_mul,same]
  exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left zero_le_one).trans cost) (pow_nonneg sp.le _)
#print axioms realised_boundary_price
end KiwiLean.R007.Moments
