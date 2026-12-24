import KiwiLean.P5e.SpectralHarnack
import Mathlib.Analysis.Convex.TotallyBounded

/-! Spectral extraction from a single nontrivial bounded seed, via
Mellin-weighted convex combinations of its spatial dyadic orbit. -/
namespace KiwiLean.P5e.Cone.Caps
open MeasureTheory Metric Set Filter KiwiLean.P5e.Squash
open scoped ENNReal Topology
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {K : Set E} {v x : E} {f : E → ℝ}

def delayed (f : E → ℝ) (i : ℕ) (y : E) :=
  (weights f i)⁻¹ * orbit f (i+1) y

variable (hk : Pointed K) (hf : Profile K f)
include hk hf

omit [Nontrivial E] in
theorem weight_upper :
    ∃ C : ℝ, ∀ n : ℕ, weights f n ≤ C := by
  obtain ⟨M,hM⟩ := hf.bdd
  refine ⟨volume.real (ball (0:E) 1)*M,fun i ↦ ?_⟩
  have hh : ∀ x : E, orbit f i x ≤ M := fun _ ↦ hM _
  rw [← smul_eq_mul,← setIntegral_const]
  exact integral_mono ((orbit_profile hk hf i).ball_int 0 1)
    (integrableOn_const measure_ball_lt_top.ne) hh

theorem delay_bound (hp : ∀ n, 0 < weights f n) :
    ∃ L : ℝ, ∀ i, ∀ x ∈ closedBall (0:E) (3/2), delayed f i x ≤ L := by
  let V := volume.real (ball (0:E) (1/4))
  have hv : 0 < V := ENNReal.toReal_pos (measure_ball_pos _ _ (by norm_num)).ne'
    measure_ball_lt_top.ne
  refine ⟨V⁻¹,fun i x hx ↦ ?_⟩
  let z := (2:ℝ)⁻¹ • x
  have hz : dist z 0 ≤ 3/4 := by
    have hh := mem_closedBall.mp hx
    rw [dist_zero_right] at hh
    unfold z
    rw [dist_zero_right,norm_smul,Real.norm_of_nonneg (by norm_num)]
    linarith
  have ha : closedBall z (1/4) ⊆ closedBall (0:E) 2 := by
    intro w hw
    exact (dist_triangle w z 0).trans (by linarith only [hz,mem_closedBall.mp hw])
  have hb : ball z (1/4) ⊆ ball (0:E) 1 := by
    intro w hw
    exact lt_of_le_of_lt (dist_triangle w z 0) (by linarith only [hz,mem_ball.mp hw])
  have h := orbit_profile hk hf i
  have he := (h.sub_ball ha).trans
    (setIntegral_mono_set (h.ball_int 0 1) (ae_of_all _ h.nonneg) (ae_of_all _ hb))
  rw [Measure.addHaar_real_ball_center] at he
  rw [delayed,orbit_succ,inv_mul_le_iff₀ (hp i),← div_eq_mul_inv,le_div_iff₀ hv,mul_comm]
  exact he

theorem extract (hv : v ∈ interior K) (hn : v ≠ 0)
    (hx : x ∈ ball (0:E) 1) (hp : 0 < f x) : ∃ r H, BallMode K r H := by
  obtain ⟨q,hq,c,hc,hlo⟩ := weight_lower hk hf (interior_subset hv) hn hx hp
  obtain ⟨C,hhi⟩ := weight_upper hk hf
  have hpos (i : ℕ) : 0 < weights f i := lt_of_lt_of_le (by positivity) (hlo i)
  let u : ℕ → C(↥(Disk E),ℝ) := fun i ↦ ⟨fun z ↦ orbit f i z.val,
    continuousOn_iff_continuous_domRestrict.mp ((orbit_profile hk hf i).cont hk hv hn)⟩
  have hd (i : ℕ) : shrinkOp E (u i) = u (i+1) := by
    ext z
    exact (orbit_succ f i z.val).symm
  have hl (i : ℕ) : ballMass E (u i) = weights f i := mass_of (u i) (f := orbit f i) (fun _ ↦ rfl)
  let G := fun i ↦ (weights f i)⁻¹ • u (i+1)
  have he (i : ℕ) (z : Disk E) : G i z = delayed f i z.val := rfl
  have ht (i : ℕ) : Profile K (delayed f i) :=
    (orbit_profile hk hf (i+1)).mul (inv_nonneg.mpr (hpos i).le)
  obtain ⟨L,hL⟩ := delay_bound hk hf hpos
  have hu : Equicontinuous (fun i ↦ ⇑(G i)) := by
    intro z
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    obtain ⟨δ,hδ,hh⟩ := (Metric.equicontinuousAt_iff.mp
      (equi hk hv hn ht hL z.property)) ε hε
    exact ⟨δ,hδ,fun w hw i ↦ hh w.val hw i⟩
  have hb : TotallyBounded (range G) := compact_range (M := L) G hu
    (fun i z ↦ ⟨(ht i).nonneg z.val,hL i z.val
      (closedBall_subset_closedBall (by norm_num : (1:ℝ) ≤ 3/2) z.property)⟩)
  have hS : IsCompact (closedConvexHull ℝ (range G)) := by
    rw [closedConvexHull_eq_closure_convexHull]
    exact hb.convexHull.closure.isCompact_of_isClosed isClosed_closure
  obtain ⟨r,hr,H,hH,hD,hA⟩ := Mellin.compact_eigen hd hl hq hc hlo hhi hS
    convex_closedConvexHull (fun i ↦ subset_closedConvexHull (mem_range_self (f := G) i))
  have h₀ := hq.trans_le hr
  refine ⟨r,read H,(hull_trace hk ht he hH).mode hk (interior_subset hv) hn h₀
    (show 0 < ballMass E H by rw [hA]; exact h₀) ?_⟩
  intro z hz
  have hh : keep ((2:ℝ)⁻¹ • z) = half E (keep z) := by
    have hz' : (2:ℝ)⁻¹ • z ∈ Disk E := (half E ⟨z,hz⟩).property
    apply Subtype.ext
    change (keep _).val = (2:ℝ)⁻¹ • (keep z).val
    rw [keep_eq hz',keep_eq hz]
  unfold read
  rw [hh]
  exact DFunLike.congr_fun hD (keep z)

#print axioms extract
end
end KiwiLean.P5e.Cone.Caps
