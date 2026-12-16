import KiwiLean.R398.BlochDisk
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Connected.TotallyDisconnected

/-! A holomorphic map into a bounded domain omitting a path from a
to a distant point has a logarithmic lift with no vertical period
in its image. A continuous logarithm is lifted over the disk times the
path parameter; differences in an exponential fiber are constant by
discreteness. This does not require the Riemann mapping theorem. -/

namespace KiwiLean.R398.Clearance

open Complex Filter Metric Set
open scoped Topology
noncomputable section

private theorem eq_of_exp_one_on_preconnected {X : Type*} [TopologicalSpace X]
    {S : Set X} (hS : IsPreconnected S) {L : X → ℂ} (hL : ContinuousOn L S)
    (hExp : ∀ x ∈ S, exp (L x) = 1) {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    L x = L y := by
  have hd : IsDiscrete (exp ⁻¹' ({1} : Set ℂ)) :=
    isDiscrete_iff_discreteTopology.mpr
      (Complex.isCoveringMapOn_exp (1:ℂ) (by simp)).discreteTopology_fiber
  have hsub : L '' S ⊆ exp ⁻¹' ({1} : Set ℂ) := by
    rintro u ⟨z,hz,rfl⟩
    exact hExp z hz
  have hs := (hS.image L hL).isDiscrete_iff_subsingleton.mp (hd.mono hsub)
  exact hs ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩

private theorem derivative_log_lift {f g : ℂ → ℂ} {z : ℂ}
    (hd : DifferentiableAt ℂ f z) (hg : ContinuousAt g z) (h0 : f z ≠ 0)
    (hExp : ∀ᶠ w in 𝓝 z, exp (g w) = f w) :
    HasDerivAt g (deriv f z/f z) z := by
  let q := fun w : ℂ => f w/f z
  have qz : q z = 1 := div_self h0
  have qd : HasDerivAt q (deriv f z/f z) z := hd.hasDerivAt.div_const _
  have logd : HasDerivAt (fun w => log (q w)+g z) (deriv f z/f z) z := by
    have hl := (Complex.hasDerivAt_log (show q z ∈ slitPlane by rw [qz]; exact one_mem_slitPlane)).comp z qd
    simpa only [qz,inv_one,one_mul,Function.comp_apply] using hl.add_const (g z)
  have hc : ContinuousAt (fun w => (g w - g z).im) z :=
    Complex.continuous_im.continuousAt.comp (hg.sub continuousAt_const)
  have hlim : Tendsto (fun w => (g w - g z).im) (𝓝 z) (𝓝 0) := by
    simpa only [ContinuousAt,sub_self,zero_im] using hc
  apply logd.congr_of_eventuallyEq
  have ht := hlim.eventually (Ioo_mem_nhds (by linarith [Real.pi_pos] : -Real.pi < 0) Real.pi_pos)
  filter_upwards [hExp,ht] with w h₁ h₂
  have hh : exp (g w-g z) = q w := by rw [exp_sub,h₁,hExp.self_of_nhds]
  change g w = log (q w)+g z
  rw [← hh,Complex.log_exp h₂.1 h₂.2.le,sub_add_cancel]

private theorem isSimplyConnected_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : Convex ℝ S) (hne : S.Nonempty) : IsSimplyConnected S := by
  let : ContractibleSpace S := hS.contractibleSpace hne
  change SimplyConnectedSpace S
  infer_instance

/-- A bound for the derivative at zero if the omitted point can escape
to outside a containing disk through the complement. This is a coarse
Koebe-type estimate with constant 256π, but works directly with
arbitrary holomorphic maps and the stated exterior path. -/
theorem derivative_le_of_exterior_path {D : Set ℂ} {R : ℝ} (hD : D ⊆ closedBall 0 R)
    {a b : ℂ} (hb : R < ‖b‖) (p : Path a b) (hp : range p ⊆ Dᶜ)
    {f : ℂ → ℂ} (hF : MapsTo f (ball 0 1) D) (hf : DifferentiableOn ℂ f (ball 0 1))
    (hf0 : f 0 = 0) : ‖deriv f 0‖ ≤ (256*Real.pi)*‖a‖ := by
  let B := ball (0:ℂ) 1
  let S : Set (ℂ × ℝ) := B ×ˢ univ
  let P := fun q : ℂ × ℝ => f q.1 - p.extend q.2
  have hB : IsOpen B := isOpen_ball
  have h0B : (0:ℂ) ∈ B := mem_ball_self zero_lt_one
  have hS : IsOpen S := hB.prod isOpen_univ
  have hC : IsSimplyConnected S :=
    isSimplyConnected_convex ((convex_ball (0:ℂ) 1).prod convex_univ) ⟨(0,0),h0B,mem_univ _⟩
  have hP : ContinuousOn P S :=
    (hf.continuousOn.comp continuous_fst.continuousOn (fun _ hz => hz.1)).sub
      (p.extend.continuous.comp continuous_snd).continuousOn
  have hout (t : ℝ) : p.extend t ∉ D := hp (p.extend_range ▸ mem_range_self t)
  have hnon : 0 ∉ P '' S := by
    rintro ⟨q,hq,hq0⟩
    exact hout q.2 ((sub_eq_zero.mp hq0) ▸ hF hq.1)
  obtain ⟨G,hG,eG⟩ := Complex.exists_continuousOn_eqOn_exp_comp hC hS hP hnon
  have he (z : ℂ) (hz : z ∈ B) (t : ℝ) : exp (G (z,t)) = f z-p.extend t :=
    eG (show (z,t) ∈ S from ⟨hz,mem_univ _⟩)
  let g := fun z : ℂ => G (z,0)
  have hg : ContinuousOn g B := hG.comp
    (continuous_id.prodMk continuous_const).continuousOn (fun _ hz => ⟨hz,mem_univ _⟩)
  have eg (z : ℂ) (hz : z ∈ B) : exp (g z) = f z-a := by unfold g; rw [he z hz,p.extend_zero]
  have hnonA (z : ℂ) (hz : z ∈ B) : f z-a ≠ 0 := by
    intro heq
    have haa := hout 0
    rw [p.extend_zero] at haa
    exact haa ((sub_eq_zero.mp heq) ▸ hF hz)
  have hgd (z : ℂ) (hz : z ∈ B) :
      HasDerivAt g (deriv f z/(f z-a)) z := by
    have d := ((hf.differentiableAt (hB.mem_nhds hz)).hasDerivAt.sub_const a)
    have hExp : ∀ᶠ w in 𝓝 z, exp (g w) = f w-a := by
      filter_upwards [hB.mem_nhds hz] with w hw
      exact eg w hw
    have hh := derivative_log_lift d.differentiableAt (hg.continuousAt (hB.mem_nhds hz))
      (hnonA z hz) hExp
    rwa [d.deriv] at hh

  have dg0 : deriv g 0 = deriv f 0/(-a) := by
    have z := (hgd 0 h0B).deriv
    rw [hf0,zero_sub] at z
    exact z
  let E := ball (0:ℂ) ‖b‖
  have hFE : MapsTo f B E :=
    fun z hz => closedBall_subset_ball hb (hD (hF hz))
  have hE0 : (0:ℂ) ∈ E := hFE h0B |> (hf0 ▸ ·)
  have hE : IsSimplyConnected E :=
    isSimplyConnected_convex (convex_ball _ _) ⟨0,hE0⟩
  have hEnon : 0 ∉ (fun z : ℂ => z-b) '' E := by
    rintro ⟨z,hz,hz0⟩
    have hz' := sub_eq_zero.mp hz0
    subst z
    exact (lt_irrefl ‖b‖) (by simpa only [E,mem_ball,dist_zero_right] using hz)
  obtain ⟨L,hL,hLe⟩ := Complex.exists_continuousOn_eqOn_exp_comp hE isOpen_ball
    (continuous_id.sub continuous_const).continuousOn hEnon
  have hpairs (z w : ℂ) (hz : z ∈ B) (hw : w ∈ B) (hzf : f z = f w) : g z = g w := by
    let Δ := fun t : ℝ => G (z,t)-G (w,t)
    have hΔ : Continuous Δ := (continuousOn_univ.mp
      ((hG.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ _ => ⟨hz,mem_univ _⟩)).sub
      (hG.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ _ => ⟨hw,mem_univ _⟩))))
    have eΔ (t : ℝ) (_ : t ∈ univ) : exp (Δ t) = 1 := by
      unfold Δ
      rw [exp_sub,he z hz,he w hw,hzf]
      exact div_self (fun h => hout t ((sub_eq_zero.mp h) ▸ hF hw))
    have hΔeq : Δ 0 = Δ 1 := eq_of_exp_one_on_preconnected isPreconnected_univ hΔ.continuousOn eΔ
      (mem_univ _) (mem_univ _)
    let Ldiff := fun x : ℂ => G (x,1)-L (f x)
    have hLdiff : ContinuousOn Ldiff B :=
      (hG.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hx => ⟨hx,mem_univ _⟩)).sub
        (hL.comp hf.continuousOn hFE)
    have eLdiff (x : ℂ) (hx : x ∈ B) : exp (Ldiff x) = 1 := by
      unfold Ldiff
      rw [exp_sub,he x hx,p.extend_one]
      have h := hLe (hFE hx)
      change exp (L (f x)) = f x-b at h
      rw [h]
      exact div_self (fun h => hout 1 (by rw [p.extend_one,← sub_eq_zero.mp h]; exact hF hx))
    have hLde : Ldiff z = Ldiff w := eq_of_exp_one_on_preconnected
      (convex_ball _ _).isPreconnected hLdiff eLdiff hz hw
    have ha : G (z,1) = G (w,1) := by
      change G (z,1)-L (f z) = G (w,1)-L (f w) at hLde
      rw [hzf] at hLde
      exact sub_left_inj.mp hLde
    have hh : Δ 1 = 0 := sub_eq_zero.mpr ha
    exact sub_eq_zero.mp (hΔeq.trans hh)
  let P₀ : ℂ := 2*(Real.pi:ℂ)*I
  have hP₀ : exp P₀ = 1 := exp_eq_one_iff.mpr ⟨1,by simp [P₀]⟩
  have hnP : P₀ ≠ 0 := by
    unfold P₀
    exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_pos.ne')) I_ne_zero
  have avoid (z : ℂ) (hz : z ∈ B) (w : ℂ) (hw : w ∈ B) : g z-g w ≠ P₀ := by
    intro hshift
    have heqw : exp (g z) = exp (g w) :=
      exp_eq_exp_iff_exp_sub_eq_one.mpr (hshift ▸ hP₀)
    rw [eg z hz,eg w hw] at heqw
    exact hnP (hshift.symm.trans (sub_eq_zero.mpr (hpairs z w hz hw (sub_left_inj.mp heqw))))
  have hb := derivative_le_of_no_period (fun z hz => (hgd z hz).differentiableAt.differentiableWithinAt) avoid
  have hnormP : ‖P₀‖ = 2*Real.pi := by
    unfold P₀
    rw [norm_mul,norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
    norm_num
  have ha : a ≠ 0 := by
    have h := hnonA 0 h0B
    rw [hf0,zero_sub,neg_ne_zero] at h
    exact h
  rw [dg0,norm_div,norm_neg,hnormP] at hb
  exact ((div_le_iff₀ (norm_pos_iff.mpr ha)).mp hb).trans_eq (by ring)

end
end KiwiLean.R398.Clearance
