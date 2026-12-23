import KiwiLean.S0002.AntiperiodicGap
import KiwiLean.S0002.FiniteVariation

/-! The finite forcing has a finite optimal solution, but competitors are arbitrary
absolutely continuous antiperiodic real functions of finite Dirichlet energy. -/
namespace KiwiLean.S0002.Jacobi
noncomputable section
open Real MeasureTheory Set Spectral
open scoped Interval Topology

/-- Integrated normal functional on a genuine function and velocity. -/
def action (g y v : ℝ→ℝ) : ℝ := ∫ x in (0:ℝ)..period,(v x^2-y x^2)/2+g x*y x

private lemma intSq {f : ℝ→ℝ} (h : MemLp f 2 dμ) :
    IntervalIntegrable (fun x ↦ f x^2) volume 0 period :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mpr h.integrable_sq

/-- Exact, nonperturbative completion of the normal Jacobi square.
Only the explicitly optimal profile q is smooth; the comparison z is AC. -/
theorem normal_shift_identity (g q qp : ℝ→ℝ) (gc : Continuous g) (qc : Continuous q)
    (pc : Continuous qp) (pac : AbsolutelyContinuousOnInterval qp 0 period)
    (op : ∀ t,deriv qp t=g t-q t) (per : qp period=qp 0)
    (z : ℝ→ℝ) (za : AbsolutelyContinuousOnInterval z 0 period)
    (z2 : MemLp (deriv z) 2 dμ) (zp : z period=z 0) :
    action g (fun x ↦ q x+z x) (fun x ↦ qp x+deriv z x) =
      action g q qp + ((∫ t in (0:ℝ)..period,(deriv z t)^2)-
        (∫ t in (0:ℝ)..period,z t^2))/2 := by
  let L (x : ℝ) := (qp x^2-q x^2)/2+g x*q x
  let Q (x : ℝ) := ((deriv z x)^2-z x^2)/2
  let C (x : ℝ) := deriv qp x*z x+qp x*deriv z x
  have Li : IntervalIntegrable L volume 0 period := (show Continuous L by dsimp [L];fun_prop).intervalIntegrable _ _
  have s1 := intSq z2
  have s2 := intSq (hL2_of_ac za)
  have Qi : IntervalIntegrable Q volume 0 period := (s1.sub s2).div_const 2
  have Ci : IntervalIntegrable C volume 0 period :=
    (pac.intervalIntegrable_deriv.mul_continuousOn za.continuousOn).add
      (za.intervalIntegrable_deriv.continuousOn_mul pc.continuousOn)
  have cancel : (∫ x in (0:ℝ)..period,C x)=0 := by
    change (∫ x in (0:ℝ)..period,deriv qp x*z x+qp x*deriv z x)=0
    rw [pac.integral_deriv_mul_eq_sub za,per,zp,sub_self]
  change (∫ x in (0:ℝ)..period,((qp x+deriv z x)^2-(q x+z x)^2)/2+g x*(q x+z x))=_
  calc
    _ = ∫ x in (0:ℝ)..period,L x+Q x+C x := by
      apply intervalIntegral.integral_congr
      intro x _
      dsimp [L,Q,C]
      rw [op];ring
    _ = _ := by
      rw [intervalIntegral.integral_add (Li.add Qi) Ci,cancel,add_zero,intervalIntegral.integral_add Li Qi]
      dsimp [Q]
      rw [intervalIntegral.integral_div,intervalIntegral.integral_sub s1 s2]
      rfl

private theorem series_analytic (S : Finset ℕ) (a : ℕ→Amplitude) :
    ContDiff ℝ 1 (expansion S a) := by
  unfold expansion harmonic
  fun_prop

private theorem series_deriv (S : Finset ℕ) (a : ℕ→Amplitude) (x : ℝ) :
    deriv (expansion S a) x=expansion S (fun m ↦ derivative m (a m)) x :=
  (HasDerivAt.fun_sum fun m (_ : m∈S) ↦ harmonic_derivative m (a m) x).deriv

private theorem series_anti (S : Finset ℕ) (odd : ∀m∈S,m%2=1) (a : ℕ→Amplitude) :
    Function.Antiperiodic (expansion S a) π := by
  intro t
  unfold expansion
  rw [←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  have o : Odd m := Nat.odd_iff.mpr (odd m hm)
  unfold harmonic
  rw [mul_add,cos_add_nat_mul_pi,sin_add_nat_mul_pi,o.neg_one_pow];ring

private theorem optimum_equation (m : ℕ) (ho : m%2=1) (hp : 3≤m) (a : Amplitude) :
    add (derivative m (derivative m (optimumMode m a))) (optimumMode m a)=force m a := by
  have non := (kinetic_pos m hp).ne'
  rw [odd_force m ho]
  unfold add derivative optimumMode scale
  dsimp
  ext <;> dsimp <;> field_simp [non] <;> unfold kinetic <;> ring

private theorem action_of_finite (O : Finset ℕ) (A η : ℕ→Amplitude) :
    action (expansion O (fun m ↦ force m (A m))) (expansion O η) (deriv (expansion O η))=
      normal O A η := by
  let u := expansion O η
  let v := expansion O (fun m ↦ derivative m (η m))
  let g := expansion O (fun m ↦ force m (A m))
  have uc := (series_analytic O η).continuous
  have vc := (series_analytic O (fun m ↦ derivative m (η m))).continuous
  have gc := (series_analytic O (fun m ↦ force m (A m))).continuous
  have sh (t : ℝ) : deriv (fun s ↦ expansion O A (s+π/2)) t =
        expansion O (fun m ↦ derivative m (rotate m (A m))) t := by
    rw [show (fun s ↦ expansion O A (s+π/2))=expansion O (fun m ↦ rotate m (A m)) by
      funext s;unfold expansion;simp_rw [harmonic_shift] ]
    exact series_deriv _ _ t
  have eg (t : ℝ) : expansion O A t+deriv (fun s ↦ expansion O A (s+π/2)) t=g t := by
    rw [sh]
    unfold g expansion
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m _
    unfold harmonic force add;dsimp;ring
  have vi : IntervalIntegrable (fun t ↦ v t^2) volume 0 period := (vc.pow 2).intervalIntegrable _ _
  have ui : IntervalIntegrable (fun t ↦ u t^2) volume 0 period := (uc.pow 2).intervalIntegrable _ _
  have gi : IntervalIntegrable (fun t ↦ g t*u t) volume 0 period := (gc.mul uc).intervalIntegrable _ _
  unfold action normal
  simp_rw [eg,series_deriv]
  change (∫ t in (0:ℝ)..period,(v t^2-u t^2)/2+g t*u t)=
    (∫ t in (0:ℝ)..period,v t*v t)/2-(∫ t in (0:ℝ)..period,u t*u t)/2+_
  rw [intervalIntegral.integral_add ((vi.sub ui).div_const 2) gi,intervalIntegral.integral_div,
    intervalIntegral.integral_sub vi ui]
  simp only [sq];ring

/-- The optimum computed from the finitely many forcing modes minimizes the
integrated functional against every AC finite-energy antiperiodic profile. No
pointwise Fourier expansion, finite-frequency premise, nor C¹ bound on η. -/
theorem actual_normal_minimum (O : Finset ℕ) (odd : ∀m∈O,m%2=1)
    (hi : ∀m∈O,3≤m) (A : ℕ→Amplitude) (η : ℝ→ℝ)
    (ηa : AbsolutelyContinuousOnInterval η 0 period)
    (ηh : MemLp (deriv η) 2 dμ) (ηo : Function.Antiperiodic η π) :
    normal O A (fun m ↦ optimumMode m (A m)) ≤
      action (expansion O (fun m ↦ force m (A m))) η (deriv η) := by
  let q0 (m : ℕ) := optimumMode m (A m)
  let q := expansion O q0
  let qp := expansion O (fun m ↦ derivative m (q0 m))
  let g := expansion O (fun m ↦ force m (A m))
  let z (x : ℝ) := η x-q x
  have qc := series_analytic O q0
  have pc := series_analytic O (fun m ↦ derivative m (q0 m))
  have gc := series_analytic O (fun m ↦ force m (A m))
  have qa : AbsolutelyContinuousOnInterval q 0 period := qc.contDiffOn.absolutelyContinuousOnInterval
  have pa : AbsolutelyContinuousOnInterval qp 0 period := pc.contDiffOn.absolutelyContinuousOnInterval
  have qdiff (t : ℝ) : HasDerivAt q (qp t) t := by
    exact HasDerivAt.fun_sum fun m (_ : m∈O) ↦ harmonic_derivative m (q0 m) t
  have po := series_anti O odd (fun m ↦ derivative m (q0 m))
  have qo := series_anti O odd q0
  have zo : Function.Antiperiodic z π := by intro x;dsimp [z,q];rw [ηo,qo];ring
  have za : AbsolutelyContinuousOnInterval z 0 period := ηa.sub qa
  have op (x : ℝ) : deriv qp x = g x-q x := by
    rw [show deriv qp x = _ from series_deriv _ _ x]
    unfold g q expansion
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m hm
    have e := optimum_equation m (odd m hm) (hi m hm) (A m)
    have E₁ := congrArg Prod.fst e
    have E₂ := congrArg Prod.snd e
    change _+_= _ at E₁ E₂
    unfold harmonic
    dsimp [q0] at *
    linear_combination Real.cos ((m:ℝ)*x)*E₁ + Real.sin ((m:ℝ)*x)*E₂
  have ed : deriv z =ᵐ[dμ] (fun x ↦ deriv η x-qp x) := by
    change ∀ᵐ x ∂volume.restrict (Ioc 0 period),deriv z x=deriv η x-qp x
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [ηa.ae_differentiableAt] with x hx hx'
    have hmem : x∈uIcc 0 period := by rw [uIcc_of_le (by positivity)];exact ⟨hx'.1.le,hx'.2⟩
    exact ((hx hmem).hasDerivAt.sub (qdiff x)).deriv
  have z2 : MemLp (deriv z) 2 dμ := (ηh.sub (hL2_of_ac pa)).ae_eq ed.symm
  have w := antiperiodic_wirtinger za z2 zo
  have idn := normal_shift_identity g q qp gc.continuous qc.continuous pc.continuous pa op
    (by simpa [period] using po.periodic_two_mul 0) z za z2
    (by simpa [period] using zo.periodic_two_mul 0)
  rw [←action_of_finite O A q0]
  have rewrite0 : action g (fun x ↦ q x+z x) (fun x ↦ qp x+deriv z x)=action g η (deriv η) := by
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le (by positivity)]
    filter_upwards [ed] with x hx
    rw [hx];dsimp [z];ring
  rw [rewrite0] at idn
  change action g q (deriv q) ≤ action g η (deriv η)
  rw [show deriv q=qp by funext t;exact (qdiff t).deriv]
  linarith

#print axioms normal_shift_identity
#print axioms actual_normal_minimum
end
end KiwiLean.S0002.Jacobi
