import KiwiLean.S0002.RadialJet
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Uniform Taylor remainder on real parameter slices of a compact family;
applied to the literal induced radial speed. No regularity of the curve's
velocity as a function of its base point is assumed. -/
namespace KiwiLean.S0002.Pullback
noncomputable section
open Real Set Metric
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def partial₀ (g : ℝ×P→ℝ) (x : ℝ×P) := fderiv ℝ g x ((1:ℝ),(0:P))

private lemma partial_smooth (g : ℝ×P→ℝ) {k : ℕ} (hg : ContDiff ℝ (k+1) g) :
    ContDiff ℝ k (partial₀ g) :=
  (hg.fderiv_right (m:=k) (by exact_mod_cast le_rfl)).clm_apply contDiff_const

private lemma slice_deriv (g : ℝ×P→ℝ) (hg : Differentiable ℝ g) (p : P) :
    deriv (fun t ↦ g (t,p))=fun t ↦ partial₀ g (t,p) := by
  funext t
  have h : HasDerivAt (fun s : ℝ ↦ (s,p)) ((1:ℝ),(0:P)) t := HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t p)
  exact ((hg (t,p)).hasFDerivAt.comp_hasDerivAt t h).deriv

/-- A cubic bound uniform over all parameters in a *chosen compact set*.
The constant is obtained from the supremum of an actual third partial. -/
theorem compact_slice_taylor (K : Set P) (hK : IsCompact K) (g : ℝ×P→ℝ)
    (hg : ContDiff ℝ 3 g) :
    ∃ C : ℝ,0≤C ∧ ∀p∈K,∀t∈Icc (-1:ℝ) 1,
      |g (t,p)-(g (0,p)+t*deriv (fun s ↦ g (s,p)) 0+
        t^2/2*iteratedDeriv 2 (fun s ↦ g (s,p)) 0)| ≤ C*|t|^3 := by
  let g1 := partial₀ g
  let g2 := partial₀ g1
  let g3 := partial₀ g2
  have H1 : ContDiff ℝ 2 g1 := partial_smooth _ (k:=2) hg
  have H2 : ContDiff ℝ 1 g2 := partial_smooth _ (k:=1) H1
  have H3 : ContDiff ℝ 0 g3 := partial_smooth _ (k:=0) H2
  have eq3 (p : P) : iteratedDeriv 3 (fun t ↦ g (t,p))=fun t ↦ g3 (t,p) := by
    calc
      _ = deriv (deriv (deriv (fun t ↦ g (t,p)))) := by rw [show (3:ℕ)=2+1 by rfl,
        iteratedDeriv_succ,show (2:ℕ)=1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one]
      _ = _ := by
        rw [slice_deriv g (hg.differentiable (by decide)) p]
        rw [slice_deriv g1 (H1.differentiable (by decide)) p]
        exact slice_deriv g2 (H2.differentiable (by decide)) p
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod hK : IsCompact (Icc (-1:ℝ) 1 ×ˢ K)).exists_bound_of_continuousOn H3.continuous.continuousOn
  refine ⟨|B|+1,by positivity,?_⟩
  intro p hp t ht
  let f (s : ℝ) := g (s,p)
  have fC : ContDiff ℝ 3 f := hg.comp (contDiff_id.prodMk contDiff_const)
  by_cases z : t=0
  · subst t;simp
  have neq : (0:ℝ)≠t := Ne.symm z
  obtain ⟨s,hs,H⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n:=2) neq fC.contDiffOn
  have near : s∈Icc (-1:ℝ) 1 := by
    have H := uIoo_subset_uIcc_self hs
    by_cases h : 0≤t
    · rw [uIcc_of_le h] at H
      exact ⟨by linarith [H.1],H.2.trans ht.2⟩
    · rw [uIcc_of_ge (le_of_not_ge h)] at H
      exact ⟨ht.1.trans H.1,by linarith [H.2]⟩
  have first : iteratedDerivWithin 1 f (uIcc 0 t) 0=deriv f 0 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc neq)
      (fC.of_succ.of_succ.contDiffAt) left_mem_uIcc,iteratedDeriv_one]
  have second : iteratedDerivWithin 2 f (uIcc 0 t) 0=iteratedDeriv 2 f 0 :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc neq) fC.of_succ.contDiffAt left_mem_uIcc
  have tay : taylorWithinEval f 2 (uIcc 0 t) 0 t=
      f 0+t*deriv f 0+t^2/2*iteratedDeriv 2 f 0 := by
    rw [taylorWithinEval_succ f 1 (uIcc 0 t) 0 t,taylorWithinEval_succ f 0 (uIcc 0 t) 0 t,taylor_within_zero_eval]
    rw [first,second];norm_num;left;ring
  change |f t-(f 0+t*deriv f 0+t^2/2*iteratedDeriv 2 f 0)|≤(|B|+1)*|t|^3
  rw [←tay,H]
  have bs : |iteratedDeriv 3 f s|≤|B|+1 := by
    change |iteratedDeriv 3 (fun t ↦ g (t,p)) s|≤_
    rw [eq3]
    exact (hB (s,p) ⟨near,hp⟩).trans (by linarith [le_abs_self B])
  simp only [sub_zero,abs_div,abs_mul,abs_pow]
  norm_num [Nat.factorial]
  have pos := mul_nonneg (abs_nonneg (iteratedDeriv 3 f s)) (pow_nonneg (abs_nonneg t) 3)
  have Z := mul_le_mul_of_nonneg_right bs (pow_nonneg (abs_nonneg t) 3)
  linarith

/-- The parameter family itself is globally C³, including all intermediate
chords; only the interpretation as a norm speed requires unit orthogonal u,z. -/
private def joint (F : E→ℝ) (x : ℝ×(E×(E×ℝ))) :=
    unitSpeedFactor F x.2.1 x.2.2.1 x.2.2.2 x.1

private theorem joint_smooth (F : E→ℝ) (hF : ContDiff ℝ 3 F) :
    ContDiff ℝ 3 (joint F) := by
  let den (x : ℝ×(E×(E×ℝ))) := denominator x.2.2.2 x.1
  have dn : ContDiff ℝ 3 den := by
    apply (show ContDiff ℝ 3 (fun x : ℝ×(E×(E×ℝ)) ↦ 1+(x.1*x.2.2.2)^2) by fun_prop).sqrt
    intro x;positivity
  have dd (x : ℝ×(E×(E×ℝ))) : den x≠0 := by dsimp [den,denominator]; positivity
  have ss : ContDiff ℝ 3 (fun x : ℝ×(E×(E×ℝ)) ↦ shiftedDirection x.2.1 x.2.2.1 x.2.2.2 x.1) :=
    (dn.inv dd).smul (by fun_prop)
  change ContDiff ℝ 3 (fun x : ℝ×(E×(E×ℝ)) ↦
    exp (x.1*(F x.2.1-F (shiftedDirection x.2.1 x.2.2.1 x.2.2.2 x.1)))*den x)
  exact (contDiff_fst.mul ((hF.comp (contDiff_fst.comp contDiff_snd)).sub (hF.comp ss))).exp.mul dn

/-- Actual uniform O(|ε|³) remainder for induced unit speed, simultaneously
for all u,z in the closed unit ball and d in a fixed bounded interval. -/
theorem uniform_unit_speed_taylor [FiniteDimensional ℝ E] (F : E→ℝ) (hF : ContDiff ℝ 3 F) (D : ℝ) :
    ∃ C : ℝ,0≤C ∧ ∀u : E,‖u‖≤1 →∀z : E,‖z‖≤1 →∀d : ℝ, |d|≤D →∀ε : ℝ, |ε|≤1 →
      |unitSpeedFactor F u z d ε-
        (1+ε*(F u-F z)+ε^2/2*twiceSecond F u z d)|≤C*|ε|^3 := by
  let K := closedBall (0:E) 1 ×ˢ (closedBall (0:E) 1 ×ˢ Icc (-D) D)
  have hK : IsCompact K := (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod isCompact_Icc)
  obtain ⟨C,hC,H⟩ := compact_slice_taylor K hK (joint F) (joint_smooth F hF)
  refine ⟨C,hC,?_⟩
  intro u hu z hz d hd ε hε
  have inside : (u,z,d)∈K := ⟨by simpa [mem_closedBall,dist_zero_right] using hu,
    by simpa [mem_closedBall,dist_zero_right] using hz,abs_le.mp hd⟩
  have k := H (u,z,d) inside ε (abs_le.mp hε)
  have jet := unit_speed_jet F hF.of_succ u z d
  change |unitSpeedFactor F u z d ε-(unitSpeedFactor F u z d 0+
      ε*deriv (unitSpeedFactor F u z d) 0+ε^2/2*iteratedDeriv 2 (unitSpeedFactor F u z d) 0)|≤_ at k
  simpa only [jet.1,jet.2.1,jet.2.2] using k

#print axioms compact_slice_taylor
#print axioms uniform_unit_speed_taylor
end
end KiwiLean.S0002.Pullback
