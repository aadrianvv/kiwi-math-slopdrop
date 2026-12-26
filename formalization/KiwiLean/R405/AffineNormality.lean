import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Tactic

/-! # R405: compact invariant sets and affine normality

For an affine advancement on the plane, tracking just two distinct points in the
compact invariant curve suffices to extract a locally uniformly convergent subsequence
of arbitrary iterates. This includes noninvertible constants, rotations, translations,
and contractions without separate multiplier cases. We also exclude all constant
locally uniform limits on any compact set mapped onto itself with two distinct points. -/

namespace KiwiLean.R405
open Set Filter Function Topology

/-- Two-point interpolation gives normality for a sequence of affine maps whenever
the images of two distinct fixed points are trapped in one compact set. -/
theorem affine_family_normal {a b : ℕ → ℂ} {x y : ℂ} (hxy : x ≠ y)
    {K : Set ℂ} (hK : IsCompact K) (hx : ∀ n, a n * x + b n ∈ K)
    (hy : ∀ n, a n * y + b n ∈ K) :
    ∃ c d : ℂ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoLocallyUniformly (fun n z => a (φ n) * z + b (φ n)) (fun z => c * z + d) atTop := by
  let v (n : ℕ) := (a n * x + b n, a n * y + b n)
  obtain ⟨p, _, φ, hφ, hlim⟩ :=
    (hK.prod hK).tendsto_subseq (x := v) (fun n => ⟨hx n, hy n⟩)
  let c := (p.1 - p.2) / (x-y)
  let d := p.1 - c * x
  have hlim' : Tendsto (fun n => (a (φ n)*x+b (φ n), a (φ n)*y+b (φ n))) atTop (𝓝 p) := hlim
  have ht1 : Tendsto (fun n => a (φ n)*x+b (φ n)) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hlim'
  have ht2 : Tendsto (fun n => a (φ n)*y+b (φ n)) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hlim'
  have ha : Tendsto (fun n => a (φ n)) atTop (𝓝 c) := by
    have hh := (ht1.sub ht2).div_const (x-y)
    change Tendsto _ _ (𝓝 ((p.1-p.2)/(x-y)))
    convert hh using 1
    funext n
    apply (eq_div_iff (sub_ne_zero.mpr hxy)).mpr
    ring
  have hb : Tendsto (fun n => b (φ n)) atTop (𝓝 d) := by
    have hh := ht1.sub (ha.mul_const x)
    convert hh using 1
    funext n
    ring
  refine ⟨c, d, φ, hφ, tendstoLocallyUniformly_iff_forall_tendsto.mpr (fun z => ?_)⟩
  let l := (atTop : Filter ℕ) ×ˢ 𝓝 z
  have hleft : Tendsto (fun w : ℕ × ℂ => c * w.2 + d) l (𝓝 (c*z+d)) :=
    (tendsto_const_nhds.mul tendsto_snd).add tendsto_const_nhds
  have hright : Tendsto (fun w : ℕ × ℂ => a (φ w.1) * w.2 + b (φ w.1)) l (𝓝 (c*z+d)) :=
    ((ha.comp tendsto_fst).mul tendsto_snd).add (hb.comp tendsto_fst)
  exact (hleft.prodMk_nhds hright).mono_right (nhds_le_uniformity _)

/-- The concrete consequence for successive iterates of the advancement. -/
theorem affine_iterates_normal (a b : ℂ) {K : Set ℂ} (hK : IsCompact K)
    (hn : K.Nontrivial) (hmap : MapsTo (fun z => a*z+b) K K) (seq : ℕ → ℕ) :
    ∃ c d : ℂ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoLocallyUniformly (fun n => (fun z => a*z+b)^[seq (φ n)])
        (fun z => c*z+d) atTop := by
  let F : ℂ → ℂ := fun z => a*z+b
  have hform : ∀ k : ℕ, ∃ A B : ℂ, ∀ z, (F^[k]) z = A*z+B := by
    intro k
    induction k with
    | zero => exact ⟨1, 0, by simp⟩
    | succ k ih =>
      obtain ⟨A, B, hAB⟩ := ih
      refine ⟨a*A, a*B+b, fun z => ?_⟩
      rw [iterate_succ_apply', hAB]; dsimp [F]; ring
  choose A B hab using hform
  obtain ⟨x, hx, y, hy, hxy⟩ := hn
  obtain ⟨c,d,φ,hφ,hp⟩ := affine_family_normal (a := fun n => A (seq n)) (b := fun n => B (seq n))
    hxy hK (fun n => (hab (seq n) x) ▸ hmap.iterate (seq n) hx)
    (fun n => (hab (seq n) y) ▸ hmap.iterate (seq n) hy)
  refine ⟨c,d,φ,hφ,?_⟩
  simpa only [← hab] using hp

/-- An attracting or parabolic constant limit cannot occur on a compact Jordan curve
whose image equals itself. This concerns actual iterates, not merely pointwise limits. -/
theorem invariant_no_constant_limit {Y : Type*} [MetricSpace Y] {s : Set Y}
    (hs : IsCompact s) (hn : s.Nontrivial) {F : Y → Y} (hF : SurjOn F s s)
    (k : ℕ → ℕ) (p : Y) :
    ¬ TendstoLocallyUniformlyOn (fun n => F^[k n]) (fun _ => p) atTop s := by
  intro hlim
  have h := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hs).mp hlim
  obtain ⟨x, hx, y, hy, hxy⟩ := hn
  have hr : 0 < dist x y / 3 := div_pos (dist_pos.mpr hxy) (by norm_num)
  obtain ⟨n, hn⟩ := ((Metric.tendstoUniformlyOn_iff.mp h) _ hr).exists
  obtain ⟨u, hu, hfu⟩ := hF.iterate (k n) hx
  obtain ⟨v, hv, hfv⟩ := hF.iterate (k n) hy
  have h₁ := hn u hu
  have h₂ := hn v hv
  rw [hfu] at h₁
  rw [hfv] at h₂
  linarith [dist_triangle_left x y p]

#print axioms affine_iterates_normal
#print axioms invariant_no_constant_limit
end KiwiLean.R405
