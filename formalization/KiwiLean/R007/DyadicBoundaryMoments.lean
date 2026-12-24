import KiwiLean.R007.ActualRosenthalRows
/-! Price the cumulative error at the boundaries of full chunks. At
most A*K^48 chunks are present, their unscaled mean-square transport
price is V*K^46 and their pth moment is at most B*K^(24p).
Dividing by K^47 gives bounded pth moments of *all* boundary sums
for every even p≥4, uniformly in K. The half-power loss to control
the maximal boundary is then independent of the requested moment. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Moments
open MeasureTheory ProbabilityTheory Filter Real Finset KiwiLean.R033

def scaledLaw (ν:Measure ℝ) (s:ℝ):Measure ℝ:=ν.map (fun x:ℝ=>x/s)
instance (ν:Measure ℝ) [IsProbabilityMeasure ν] (s:ℝ):IsProbabilityMeasure (scaledLaw ν s):=by
  unfold scaledLaw;exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
theorem scaled_moment (ν:Measure ℝ) (s:ℝ) (sp:0<s) (k:ℕ):
    moment (scaledLaw ν s) k=moment ν k/s^k :=by
  unfold moment scaledLaw
  rw [integral_map (by fun_prop) (by fun_prop)]
  simp only [abs_div,abs_of_pos sp,div_pow,integral_div]
theorem scaled_integrable (ν:Measure ℝ) (s:ℝ) (sp:0<s) (k:ℕ)
    (I:Integrable (fun x:ℝ=>|x|^k) ν):Integrable (fun x:ℝ=>|x|^k) (scaledLaw ν s):=by
  unfold scaledLaw
  apply (integrable_map_measure (by fun_prop) (by fun_prop)).mpr
  simpa only [Function.comp_def,abs_div,abs_of_pos sp,div_pow] using I.div_const (s^k)
theorem scaled_centered (ν:Measure ℝ) (s:ℝ) (H:(∫x,x ∂ν)=0):
    (∫x,x ∂scaledLaw ν s)=0:=by
  unfold scaledLaw
  rw [integral_map (by fun_prop) (by fun_prop : AEStronglyMeasurable (fun x:ℝ=>x) _)]
  simp only [integral_div,H,zero_div]

theorem normalized_boundary_moment (ν:ℕ→Measure ℝ)[∀i,IsProbabilityMeasure (ν i)]
    (p:ℕ)(four:4≤p)(ev:Even p)(K A V B:ℝ)(K1:1≤K)(V0:0≤V)(B0:0≤B)
    (center:∀i,(∫x,x ∂ν i)=0) (int:∀i,Integrable (fun x:ℝ=>|x|^p) (ν i))
    (m:ℕ)(bound:(m:ℝ)≤A*K^48)
    (var:∀i∈range m,moment (ν i) 2≤V*K^46)
    (high:∀i∈range m,moment (ν i) p≤B*K^(24*p)):
    let Q:=fun i=>scaledLaw (ν i) (K^47)
    ∀t≤m, 1+moment (arraySumLaw Q t) p≤exp (2^p*A*(V+B)):=by
  intro Q t tm
  have K0:0<K:=zero_lt_one.trans_le K1
  have s0:0<K^47:=pow_pos K0 _
  have K48:0<K^48:=pow_pos K0 _
  have low_moment (i:ℕ) (ih:i∈range m):moment (Q i) 2≤V/K^48:=by
    rw [show Q i=scaledLaw (ν i) (K^47) from rfl,scaled_moment _ _ s0]
    apply (div_le_div_of_nonneg_right (var i ih) (sq_nonneg _)).trans_eq
    field_simp [K0.ne']
  have high_moment (i:ℕ) (ih:i∈range m):moment (Q i) p≤B/K^48:=by
    rw [show Q i=scaledLaw (ν i) (K^47) from rfl,scaled_moment _ _ s0]
    apply (div_le_div_iff₀ (pow_pos s0 _) K48).mpr
    calc moment (ν i) p*K^48≤(B*K^(24*p))*K^48:=mul_le_mul_of_nonneg_right (high i ih) K48.le
         _=B*K^(24*p+48):=by rw [pow_add,mul_assoc]
         _≤B*K^(47*p):=mul_le_mul_of_nonneg_left (pow_le_pow_right₀ K1 (by omega)) B0
         _=B*(K^47)^p:=by rw [pow_mul]
  have R:=row_moment_bound Q p (by omega) ev (fun i=>scaled_integrable (ν i) _ s0 p (int i))
    (fun i=>scaled_centered (ν i) _ (center i)) t
  apply R.trans;apply Real.exp_le_exp.mpr
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have J:=sum_le_sum (s:=range t) (fun i hi=>add_le_add (low_moment i ((range_mono tm) hi)) (high_moment i ((range_mono tm) hi)))
  rw [sum_const,card_range,nsmul_eq_mul] at J
  have N:0≤(V+B)/K^48:=div_nonneg (add_nonneg V0 B0) K48.le
  rw [←add_div] at J
  have L:(t:ℝ)≤(m:ℝ):=by exact_mod_cast tm
  exact J.trans ((mul_le_mul_of_nonneg_right (L.trans bound) N).trans_eq (by field_simp [K48.ne']))

#print axioms normalized_boundary_moment
end KiwiLean.R007.Moments
