import KiwiLean.R007.ExactMacroPhysicalCovariance
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
/-! An arbitrary moving late wing has an even consecutive window of a
fixed fraction of the temperature. Its leftover (possibly odd) cells
are not discarded from the mark or total area. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Finset Set
open scoped Topology

theorem true_even_width {a b:ℝ}(M:ℕ→ℝ)(P:∀k,0<M k)(large:Tendsto M atTop atTop)
    (L w:ℕ→ℕ)(left:Tendsto (fun k=>knot (M k) (L k) 0) atTop (𝓝 a))
    (right:Tendsto (fun k=>knot (M k) (L k) (w k)) atTop (𝓝 b)):
    Tendsto (fun k=>((w k/2:ℕ):ℝ)/M k) atTop (𝓝 ((b-a)/2)):=by
  have W:Tendsto (fun k=>(w k:ℝ)/M k) atTop (𝓝 (b-a)):=by
    apply (right.sub left).congr;intro k;unfold knot;push_cast;ring
  have one:Tendsto (fun k=>(1:ℝ)/M k) atTop (𝓝 0):=tendsto_const_nhds.div_atTop large
  have rem:Tendsto (fun k=>((w k%2:ℕ):ℝ)/M k) atTop (𝓝 0):=by
    apply squeeze_zero (fun k=>div_nonneg (Nat.cast_nonneg _) (P k).le) _ one
    intro k;apply div_le_div_of_nonneg_right _ (P k).le
    exact_mod_cast (show w k%2≤1 by omega)
  apply (show Tendsto (fun k=>(((w k:ℝ)/M k)-((w k%2:ℕ):ℝ)/M k)/2) atTop (𝓝 ((b-a)/2)) by
    simpa only[sub_zero] using (W.sub rem).div_const 2).congr
  intro k
  have e:((w k:ℝ))=2*((w k/2:ℕ):ℝ)+((w k%2:ℕ):ℝ):=by
    exact_mod_cast (show w k=2*(w k/2)+w k%2 by omega)
  rw [e];ring

theorem arc_physical_scale (M:ℕ→ℝ)(N:ℕ→ℕ)(one:∀j,1≤M j)(large:Tendsto M atTop atTop)
    {c B ρ:ℝ}(cp:0<c)(bp:0<B)(rp:0<ρ)(lo:∀j,c*M j≤(N j:ℝ))(hi:∀j,(N j:ℝ)≤B*M j):
    let s:=fun j=>M j*sqrt (M j)
    (∀j,(s j)^2≤(1/c^3)*(N j:ℝ)^3) ∧ Tendsto (fun j=>2*s j/(N j:ℝ)) atTop atTop ∧
        Tendsto (fun j=>s j*exp (-ρ*(N j:ℝ))) atTop (𝓝 0):=by
  intro s
  have P(j):0<M j:=zero_lt_one.trans_le (one j)
  have Np(j):0<(N j:ℝ):=(mul_pos cp (P j)).trans_le (lo j)
  have bd(j):M j≤(N j:ℝ)/c:=(le_div_iff₀ cp).mpr (by simpa only[mul_comm] using lo j)
  have sq(j):(s j)^2≤(1/c^3)*(N j:ℝ)^3:=by
    have H:=pow_le_pow_left₀ (P j).le (bd j) 3
    dsimp[s];rw [mul_pow,sq_sqrt (P j).le,show (M j)^2*M j=(M j)^3 by ring]
    simpa only [div_pow,one_div,mul_comm (c^3)⁻¹,←div_eq_mul_inv] using H
  have div:Tendsto (fun j=>2*s j/(N j:ℝ)) atTop atTop:=by
    apply tendsto_atTop_mono _ ((tendsto_sqrt_atTop.comp large).const_mul_atTop (by positivity:0<2/B))
    intro j;apply (le_div_iff₀ (Np j)).mpr
    have T:=mul_le_mul_of_nonneg_left (hi j) (show 0≤(2/B)*sqrt (M j) by positivity)
    dsimp[s];convert T using 1;field_simp
  have infN:Tendsto (fun j=>(N j:ℝ)) atTop atTop:=tendsto_atTop_mono lo (large.const_mul_atTop cp)
  have Z: Tendsto (fun j=>(N j:ℝ)^2*exp (-ρ*(N j:ℝ))) atTop (𝓝 0):=by
    have X:=(tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2:ℝ) ρ rp).comp infN
    convert X using 1;funext j;dsimp only [Function.comp_apply];rw [show (2:ℝ)=((2:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  refine ⟨sq,div,?_⟩
  apply squeeze_zero (fun j=>by dsimp[s];positivity [P j]) _ (by simpa only[mul_zero] using Z.const_mul (1/c^2))
  intro j
  have sr:sqrt (M j)≤M j:=sqrt_le_self_iff.mpr (Or.inr (one j))
  have p2:=pow_le_pow_left₀ (P j).le (bd j) 2
  have Q:s j≤(1/c^2)*(N j:ℝ)^2:=by
    have Q':M j*sqrt (M j)≤(M j)^2:=by simpa [pow_two] using mul_le_mul_of_nonneg_left sr (P j).le
    exact Q'.trans (p2.trans_eq (by rw [div_pow];ring))
  simpa only[mul_assoc] using mul_le_mul_of_nonneg_right Q (exp_pos _).le

#print axioms true_even_width
#print axioms arc_physical_scale
end KiwiLean.R007.BlockFourier.MacroBridge
