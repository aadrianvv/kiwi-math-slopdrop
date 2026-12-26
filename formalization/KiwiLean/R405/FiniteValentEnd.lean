import KiwiLean.R405.FiniteEndOmission
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Tactic

/-! # Finite-valent holomorphic maps extend meromorphically at isolated ends

The omitted-ball argument and bounded reciprocal handle poles as well as removable
points. No Picard, Casorati–Weierstrass, properness, or surjectivity is assumed. -/
namespace KiwiLean.R405
open Set Filter Topology Metric Complex

/-- Finite valence supplies both openness at every point of the punctured disk
(including critical points), and a genuinely omitted target ball near the end. -/
theorem finite_valent_omitted_ball {f : ℂ → ℂ} {x : ℂ} {R : ℝ} (hR : 0 < R)
    (ha : AnalyticOnNhd ℂ f (ball x R \ {x}))
    (hf : ∀ y, ((ball x R \ {x}) ∩ f ⁻¹' {y}).Finite) :
    ∃ r : ℝ, 0<r ∧ r≤R ∧ ∃ a : ℂ, ∃ d : ℝ, 0<d ∧
      ∀ z∈ball x r \ {x}, d ≤ ‖f z - a‖ := by
  let r (n : ℕ) : ℝ := min R (1/((n:ℝ)+1))
  let U (n : ℕ) := ball x (r n) \ {x}
  have hr (n : ℕ) : 0<r n := lt_min hR (by positivity)
  have hsub (n : ℕ) : U n ⊆ ball x R \ {x} :=
    sdiff_subset_sdiff_left (ball_subset_ball (min_le_left _ _))
  have hU (n : ℕ) : IsOpen (U n) := isOpen_ball.sdiff isClosed_singleton
  have him (n : ℕ) : IsOpen (f '' U n) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨z,hz,rfl⟩
    rcases (ha z (hsub n hz)).eventually_constant_or_nhds_le_map_nhds with hc|ho
    · exfalso
      apply infinite_of_mem_nhds z (s := (ball x R \ {x}) ∩ f ⁻¹' {f z}) _ (hf (f z))
      filter_upwards [(hU n).mem_nhds hz,hc] with w hw he using ⟨hsub n hw,he⟩
    · exact ho (Filter.image_mem_map ((hU n).mem_nhds hz))
  have hs : ∀ V ∈ 𝓝 x, ∃ n, U n ⊆ V := by
    intro V hV
    obtain ⟨n,_,hn⟩ := nhds_basis_ball_inv_nat_succ.mem_iff.mp hV
    exact ⟨n,fun _ hz => hn (ball_subset_ball (min_le_right _ _) hz.1)⟩
  have hfin (y : ℂ) : ((⋃ n, U n) ∩ f ⁻¹' {y}).Finite :=
    (hf y).subset (inter_subset_inter_left _ (iUnion_subset hsub))
  obtain ⟨n,a,hn⟩ := finite_end_omission f x U (fun _ hx => hx.2 rfl) hs him hfin
  obtain ⟨d,hd,hdb⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl a hn
  refine ⟨r n,hr n,min_le_left _ _,a,d,hd,?_⟩
  intro z hz
  by_contra! h
  have hb : f z ∈ ball a d := by simpa only [Metric.mem_ball,dist_eq_norm] using h
  exact hdb hb (subset_closure (mem_image_of_mem f hz))

/-- The extension is meromorphic in Mathlib's actual punctured-germ sense. In
particular, terms for which a pole occurs have not been thrown away. -/
theorem finite_valent_end_meromorphic {f : ℂ → ℂ} {x : ℂ} {R : ℝ} (hR : 0 < R)
    (ha : AnalyticOnNhd ℂ f (ball x R \ {x}))
    (hf : ∀ y, ((ball x R \ {x}) ∩ f ⁻¹' {y}).Finite) : MeromorphicAt f x := by
  classical
  obtain ⟨r,hr,hrR,a,d,hd,hsep⟩ := finite_valent_omitted_ball hR ha hf
  let u := fun z => (f z - a)⁻¹
  have hb : BddAbove (norm ∘ u '' (ball x r \ {x})) := by
    refine ⟨d⁻¹,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    change ‖(f z - a)⁻¹‖ ≤ d⁻¹
    rw [norm_inv]; exact inv_anti₀ hd (hsep z hz)
  have hD : DifferentiableOn ℂ u (ball x r \ {x}) := by
    intro z hz
    have H := ha z ⟨ball_subset_ball hrR hz.1,hz.2⟩
    have hn : f z-a ≠ 0 := norm_pos_iff.mp (hd.trans_le (hsep z hz))
    exact ((H.differentiableAt.sub_const a).inv hn).differentiableWithinAt
  have hU := Complex.differentiableOn_update_limUnder_of_bddAbove
    (Metric.ball_mem_nhds x hr) hD hb
  have hA := hU.analyticAt (Metric.ball_mem_nhds x hr)
  let v := Function.update u x (limUnder (𝓝[≠] x) u)
  have hm : MeromorphicAt v x := hA.meromorphicAt
  refine ((MeromorphicAt.const a x).add hm.inv).congr ?_
  filter_upwards [Function.update_eventuallyEq_nhdsNE u x x (limUnder (𝓝[≠] x) u)] with z hz
  change a + (v z)⁻¹ = f z
  change v z=u z at hz
  rw [hz]; simp [u]

/-- End charts for both standard punctures. All nonzero fibers and little complex
coordinates are the original ones, on both the affine and reciprocal charts. -/
theorem finite_valent_affine_and_reciprocal {f : ℂ → ℂ}
    (ha : ∀ z : ℂ, z≠0 → AnalyticAt ℂ f z)
    (hf : ∀ y : ℂ, ({0}ᶜ ∩ f ⁻¹' {y}).Finite) :
    MeromorphicAt f 0 ∧ MeromorphicAt (fun z : ℂ => f z⁻¹) 0 := by
  have hbase (F : ℂ → ℂ) (h : ∀ z : ℂ, z≠0 → AnalyticAt ℂ F z)
      (hF : ∀ y : ℂ, ({0}ᶜ ∩ F ⁻¹' {y}).Finite) : MeromorphicAt F 0 := by
    apply finite_valent_end_meromorphic (R:=1) zero_lt_one
    · exact fun z hz => h z hz.2
    · exact fun y => (hF y).subset (fun _ hz => ⟨hz.1.2,hz.2⟩)
  refine ⟨hbase f ha hf,hbase _ ?_ ?_⟩
  · intro z hz
    exact (ha _ (inv_ne_zero hz)).comp (analyticAt_inv hz)
  · intro y
    have h := (hf y).preimage (inv_injective.injOn)
    exact h.subset (fun z hz => ⟨inv_ne_zero hz.1,hz.2⟩)

#print axioms finite_valent_end_meromorphic
#print axioms finite_valent_affine_and_reciprocal
end KiwiLean.R405
