import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Rigidification of a close first Fourier curve. Values at three angles
are sufficient; no geodesic, a priori plane, or longitude is assumed. -/
namespace KiwiLean.S0002.Spectral
noncomputable section
open Real NormedSpace
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma normalized_distance (x : E) (h : x≠0) :
    ‖x-NormedSpace.normalize x‖=|‖x‖-1| := by
  calc
    _ = ‖(‖x‖-1) • NormedSpace.normalize x‖ := by rw [sub_smul,one_smul,norm_smul_normalize]
    _ = _ := by rw [norm_smul,Real.norm_eq_abs,norm_normalize h,mul_one]

private lemma nearunit_square {x d : ℝ} (hd : 0≤d) (hsmall : d≤1/100)
    (hx : |x-1|≤d) : |x^2-1|≤3*d := by
  have B := abs_le.mp hx
  have C : |x+1|≤3 := abs_le.mpr ⟨by linarith,by linarith⟩
  rw [show x^2-1=(x-1)*(x+1) by ring,abs_mul]
  simpa only [mul_comm d 3] using mul_le_mul hx C (abs_nonneg _) hd

/-- If the candidate ellipse is δ-close to the sphere at 0, π/2 and
π/4, one can choose an actual orthonormal pair within δ and 15δ. -/
theorem first_frame_of_three_points (A B : E) {d : ℝ} (hd : 0≤d) (ds : d≤1/100)
    (hA : |‖A‖-1|≤d) (hB : |‖B‖-1|≤d)
    (hC : |‖(Real.sqrt 2)⁻¹ • (A+B)‖-1|≤d) :
    ∃ (e₁ e₂ : E),‖e₁‖=1 ∧ ‖e₂‖=1 ∧ ⟪e₁,e₂⟫_ℝ=0 ∧
      ‖A-e₁‖≤d ∧ ‖B-e₂‖≤15*d := by
  have hAp := abs_le.mp hA
  have A0 : A≠0 := by intro z;rw [z,norm_zero] at hAp;linarith
  have Apos := norm_pos_iff.mpr A0
  have C2 := nearunit_square hd ds hC
  have B2 := abs_le.mp (nearunit_square hd ds hB)
  have A2 := abs_le.mp (nearunit_square hd ds hA)
  have rt : (0:ℝ)<Real.sqrt 2 := by positivity
  have sq : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  have idn : ‖(Real.sqrt 2)⁻¹ • (A+B)‖^2=‖A+B‖^2/2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr rt),mul_pow,inv_pow,sq];ring
  rw [idn,norm_add_sq_real] at C2
  have Cb := abs_le.mp C2
  have ab : |⟪A,B⟫_ℝ|≤6*d := abs_le.mpr ⟨by linarith,by linarith⟩
  let e := NormedSpace.normalize A
  have he : ‖e‖=1 := norm_normalize A0
  let k := ⟪e,B⟫_ℝ
  have keq : k=⟪A,B⟫_ℝ/‖A‖ := by dsimp [k,e,NormedSpace.normalize];rw [real_inner_smul_left];ring
  have k7 : |k|≤7*d := by
    rw [keq,abs_div,abs_of_pos Apos]
    apply (div_le_iff₀ Apos).2
    have la : (99/100:ℝ)≤‖A‖ := by linarith
    have M := mul_le_mul_of_nonneg_left la (show 0≤7*d by positivity)
    linarith
  let w := B-k • e
  have gap : ‖B-w‖=|k| := by dsimp [w];rw [sub_sub_cancel,norm_smul,Real.norm_eq_abs,he,mul_one]
  have Dw := abs_norm_sub_norm_le B w
  rw [gap] at Dw
  have W8 : |‖w‖-1|≤8*d := by
    obtain ⟨l,r⟩ := abs_le.mp Dw
    obtain ⟨l',r'⟩ := abs_le.mp hB
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have W0 : w≠0 := by
    intro W
    rw [W,norm_zero] at W8
    norm_num at W8
    linarith
  refine ⟨e,NormedSpace.normalize w,he,norm_normalize W0,?_,(normalized_distance A A0).le.trans hA,?_⟩
  · have ew : ⟪e,w⟫_ℝ=0 := by
      dsimp [w];rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,he];dsimp [k];ring
    rw [NormedSpace.normalize,real_inner_smul_right,ew,mul_zero]
  · have tre := dist_triangle B w (NormedSpace.normalize w)
    simp only [dist_eq_norm] at tre
    rw [gap,normalized_distance w W0] at tre;linarith only [tre,k7,W8]

#print axioms first_frame_of_three_points
end
end KiwiLean.S0002.Spectral
