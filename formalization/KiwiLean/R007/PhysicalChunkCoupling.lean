import KiwiLean.R007.PhysicalChunkBudget
/-! An explicit polynomial-rate coordinate coupling on genuine
heterogeneous restricted partition wings. The auxiliary target is
an arbitrary entire marked standard Borel Gaussian realization:
there is no scalar coupling with lost endpoint or path information. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open ProbabilityTheory MeasureTheory Filter Finset Real KiwiLean.R033

def decayConstant:ℝ:=cubicConstant/(exp (-1))^2
def fourthConstant:ℝ:=25/(exp (-1))^2+3
def transportConstant:ℝ:=1+9*(fourthConstant+∫z,z^4 ∂gaussianReal 0 1)+8*decayConstant+18

theorem cubic_scale_decay (h:ℕ→ℝ) (hp:∀j,0<h j) (d k:ℕ) (kp:0<k) (size:k^48≤d) (H:∀i∈range d,h i≤1):
    let V:=chunkVariance h hp d
    thirdBudget (fun i=>expSuccess (h i) (hp i)) (fun i=>h i/sqrt V) d ≤ decayConstant/(k:ℝ)^24:=by
  intro V
  let a:=exp (-1)
  have ap:0<a:=Real.exp_pos _
  have al:a≤1:=Real.exp_le_one_iff.mpr (by norm_num)
  have kp':0<(k:ℝ):=by exact_mod_cast kp
  have large:(k:ℝ)^48≤(d:ℝ):=by exact_mod_cast size
  have dp:0<(d:ℝ):=(pow_pos kp' _).trans_le large
  have var:(d:ℝ)*a≤V:=(chunk_variance_bounds h hp d H).1
  have vp:0<V:=(mul_pos dp ap).trans_le var
  let s:=sqrt V
  have sp:0<s:=Real.sqrt_pos.mpr vp
  have S:s^2=V:=Real.sq_sqrt vp.le
  have root:a*(k:ℝ)^24 ≤s:=by
    apply Real.le_sqrt_of_sq_le
    calc (a*(k:ℝ)^24)^2=(a*a)*(k:ℝ)^48:=by ring
         _≤a*(k:ℝ)^48:=mul_le_mul_of_nonneg_right (mul_le_of_le_one_left ap.le al) (by positivity)
         _≤a*(d:ℝ):=mul_le_mul_of_nonneg_left large ap.le
         _≤V:=by simpa only [mul_comm] using var
  have T:((d:ℝ)*a)*(a*(k:ℝ)^24)≤s^2*s:=mul_le_mul (var.trans_eq S.symm) root (by positivity) (sq_nonneg _)
  have Q:=scaled_third_budget h hp s sp d H
  apply Q.trans
  change (d:ℝ)*cubicConstant/s^3≤(cubicConstant/a^2)/(k:ℝ)^24
  apply (div_le_div_iff₀ (pow_pos sp 3) (pow_pos kp' 24)).mpr
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (sq_pos_of_pos ap)).mpr
  nlinarith only [mul_le_mul_of_nonneg_left T cubicConstant_pos.le]

/-- Every dyadic chunk with d≥k^48 positions has a genuine marked
coupling with mean-square error ≤ C/k² after variance normalization.
In particular its RMS error decays at a positive uniform power of d. -/
theorem physical_chunk_coupling {Y:Type*} [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (h:ℕ→ℝ) (hp:∀j,0<h j) (d k:ℕ) (kp:0<k) (size:k^48≤d) (H:∀i∈range d,h i≤1)
    (μ:Measure Y) [IsProbabilityMeasure μ] (g:Y→ℝ) (hg:MeasurePreserving g μ (gaussianReal 0 1)):
    let V:=chunkVariance h hp d
    let p:=fun i=>expSuccess (h i) (hp i)
    let w:=fun i=>h i/sqrt V
    let f:=centeredStatistic (fun i:Fin d=>p i.val) (fun i=>w i.val)
    ∃Q:Measure ((ℝ×(Fin d→ℕ))×Y),IsProbabilityMeasure Q ∧
      MeasurePreserving (fun z:((ℝ×(Fin d→ℕ))×Y)=>z.1.2) Q (blockLaw (fun i:Fin d=>p i.val)) ∧
      MeasurePreserving Prod.snd Q μ ∧ (∫z,(f z.1.2-g z.2)^2 ∂Q) ≤transportConstant/(k:ℝ)^2:=by
  intro V p w f
  have dp:0<d:=(Nat.pow_pos kp).trans_le size
  have vp:0<V:=(mul_pos (by exact_mod_cast dp : 0<(d:ℝ)) (Real.exp_pos _)).trans_le (chunk_variance_bounds h hp d H).1
  have kp':0<(k:ℝ):=by exact_mod_cast kp
  let r:=1/(k:ℝ)^6
  have rp:0<r:=by dsimp [r];positivity
  obtain ⟨Q,hQ,h1,h2,B⟩:=actual_geometric_chunk_lift p w d (fun i=>expSuccess_ne _ _) (chunk_variance_normalized h hp vp) k kp r rp μ g hg
  refine ⟨Q,hQ,h1,h2,B.trans ?_⟩
  have F:(∫z,z^4 ∂geometricChunk p w d)≤fourthConstant:=normalized_fourth h hp dp H
  have T:thirdBudget p w d≤decayConstant/(k:ℝ)^24:=cubic_scale_decay h hp d k kp size H
  have k2:0≤(k:ℝ)^2:=sq_nonneg _
  have k4:0≤(6:ℝ)*(k:ℝ)^4:=by positivity
  have r0:|-1/r|=(k:ℝ)^6:=by
    rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by norm_num) rp.le : -1/r≤0)]
    dsimp [r];field_simp
  rw [r0]
  have F':1+9*((∫z,z^4 ∂geometricChunk p w d)+(∫z,z^4 ∂gaussianReal 0 1))≤
      1+9*(fourthConstant+∫z,z^4 ∂gaussianReal 0 1):=by linarith only [F]
  have T':=add_le_add (mul_le_mul_of_nonneg_left T (show 0≤(4/3:ℝ)*((k:ℝ)^6)^3 by positivity)) (le_refl (3*r))
  apply (add_le_add (div_le_div_of_nonneg_right F' k2) (mul_le_mul_of_nonneg_left T' k4)).trans_eq
  dsimp only [r,transportConstant];field_simp [kp'.ne'];ring

#print axioms cubic_scale_decay
#print axioms physical_chunk_coupling
end KiwiLean.R007.BlockFourier
