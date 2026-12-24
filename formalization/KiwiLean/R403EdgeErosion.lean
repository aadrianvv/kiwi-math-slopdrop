import KiwiLean.R403Geometry
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-! # Removing an exposed edge as a Minkowski summand

In a centrally symmetric planar convex body every line parallel to a
given edge cuts off a chord at least as long as that edge. Indeed the
body contains both the edge and its opposite, and hence a translate of
the edge at every intermediate height. Removing that segment leaves a
centrally symmetric body whose chosen supporting line meets it at just
one point. This argument also applies if the residual body is a segment.
-/

set_option autoImplicit false

open Set Module
open scoped Pointwise

namespace KiwiLean.R403

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}

/-- The base points of all translates of the segment from zero to v
inside a convex body. -/
def edgeErosion (K : Set E) (v : E) : Set E :=
  {x | x ∈ K ∧ x + v ∈ K}

omit [NormedSpace ℝ E] in
theorem compact_edgeErosion (hK : IsCompact K) (v : E) : IsCompact (edgeErosion K v) :=
  hK.inter_right (hK.isClosed.preimage (continuous_id.add continuous_const))

theorem convex_edgeErosion (hc : Convex ℝ K) (v : E) : Convex ℝ (edgeErosion K v) := by
  intro x hx y hy a b ha hb hab
  refine ⟨hc hx.1 hy.1 ha hb hab, ?_⟩
  have he : a • x + b • y + v = a • (x + v) + b • (y + v) := by
    calc
      _ = a • x + b • y + (a+b) • v := by rw [hab, one_smul]
      _ = _ := by module
  rw [he]
  exact hc hx.2 hy.2 ha hb hab

theorem symmetric_edgeErosion (hs : CentrallySymmetric K) (v : E) :
    CentrallySymmetric (edgeErosion K v) := by
  obtain ⟨c, hc⟩ := hs
  refine ⟨c - (1/2:ℝ) • v, fun x => ?_⟩
  have he : (c - (1/2:ℝ) • v) + (c - (1/2:ℝ) • v) - x = c + c - (x + v) := by module
  simp only [edgeErosion, mem_ofPred_eq, he, show c + c - (x + v) + v = c + c - x by abel,
    ← hc, and_comm]

theorem exists_positive_form {v : E} (hv : v ≠ 0) : ∃ f : E →L[ℝ] ℝ, 0 < f v := by
  obtain ⟨f, _, hf⟩ := exists_dual_vector ℝ v (norm_ne_zero_iff.mpr hv)
  exact ⟨f, by simpa [hf] using (norm_pos_iff.mpr hv)⟩

/-- On any line containing a full copy of the segment, the original
interval is recovered by adding the segment to the compressed interval. -/
private theorem mem_edgeErosion_add {y v : E} (hc : Convex ℝ K)
    (hy : y ∈ edgeErosion K v) {a : ℝ} (ha : y + a • v ∈ K) :
    y + a • v ∈ edgeErosion K v + segment ℝ (0:E) v := by
  have hline : Convex ℝ {t : ℝ | y + t • v ∈ K} := by
    simpa only [preimage, AffineMap.lineMap_apply_module', add_sub_cancel_left, add_comm _ y]
      using hc.affine_preimage (AffineMap.lineMap y (y + v))
  have h0 : y + (0:ℝ) • v ∈ K := by simpa using hy.1
  have h1 : y + (1:ℝ) • v ∈ K := by simpa using hy.2
  rcases le_total a 0 with h | h
  · have hm : y + (a + 1) • v ∈ K :=
      hline.ordConnected.out ha h1 (show a+1 ∈ Icc a 1 by constructor <;> linarith)
    rw [add_smul, one_smul, ← add_assoc] at hm
    exact ⟨_, ⟨ha, hm⟩, _, left_mem_segment ℝ (0:E) v, add_zero _⟩
  rcases le_total a 1 with h' | h'
  · refine ⟨y, hy, a • v, ?_, rfl⟩
    rw [segment_eq_image]
    exact ⟨a, ⟨h, h'⟩, by simp⟩
  have hm : y + (a - 1) • v ∈ K :=
    hline.ordConnected.out h0 ha (show a-1 ∈ Icc 0 a by constructor <;> linarith)
  have he : y + (a - 1) • v + v = y + a • v := by module
  exact ⟨_, ⟨hm, he.symm ▸ ha⟩, _, right_mem_segment ℝ (0:E) v, he⟩

variable [FiniteDimensional ℝ E]

/-- The kernel of a nonzero planar functional is spanned by any one
nonzero vector in it. -/
theorem planar_kernel_span (hd : finrank ℝ E = 2)
    {g : E →L[ℝ] ℝ} (hg : g ≠ 0) {v : E} (hv : v ≠ 0) (hgv : g v = 0)
    {x : E} (hx : g x = 0) : ∃ a : ℝ, a • v = x := by
  have hne : g.toLinearMap ≠ 0 := fun h => hg (by ext z; exact LinearMap.congr_fun h z)
  have hr := g.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (LinearMap.surjective_of_ne_zero hne),
    finrank_top, Module.finrank_self, hd] at hr
  have he : ℝ ∙ v = g.toLinearMap.ker :=
    Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hgv)
      (by rw [finrank_span_singleton hv]; omega)
  exact Submodule.mem_span_singleton.mp (he.symm ▸ (show x ∈ g.toLinearMap.ker from hx))

private theorem edge_decomposition (hd : finrank ℝ E = 2)
    (hc : Convex ℝ K) (hs : CentrallySymmetric K)
    {g : E →L[ℝ] ℝ} (hg : g ≠ 0) {v : E} (hv : v ≠ 0) (hgv : g v = 0)
    {p : E} (hp : p ∈ edgeErosion K v) (hmax : ∀ x ∈ K, g x ≤ g p) :
    K = edgeErosion K v + segment ℝ (0:E) v := by
  apply Subset.antisymm
  · obtain ⟨c, hsym⟩ := hs
    have hlow : c + c - (p + v) ∈ edgeErosion K v :=
      ⟨(hsym _).mp hp.2, by rw [show c + c - (p + v) + v = c + c - p by abel]
                            exact (hsym _).mp hp.1⟩
    intro x hx
    have hlo : g (c+c-(p+v)) ≤ g x := by
      have hh := hmax _ ((hsym _).mp hx)
      rw [map_sub] at hh
      rw [map_sub, map_add g p, hgv]
      linarith
    have hcon : Convex ℝ (g '' edgeErosion K v) :=
      (convex_edgeErosion hc v).linear_image g.toLinearMap
    obtain ⟨y, hy, hxy⟩ := hcon.ordConnected.out (mem_image_of_mem g hlow)
      (mem_image_of_mem g hp) (show g x ∈ Icc _ _ from ⟨hlo, hmax x hx⟩)
    obtain ⟨a, he⟩ := planar_kernel_span hd hg hv hgv
      (show g (x-y) = 0 by rw [map_sub, hxy, sub_self])
    have he' : x = y + a • v := by rw [he]; abel
    rw [he'] at hx ⊢
    exact mem_edgeErosion_add hc hy hx
  · rintro _ ⟨y, hy, u, hu, rfl⟩
    rw [segment_eq_image] at hu
    obtain ⟨t, ht, rfl⟩ := hu
    simpa only [smul_zero, zero_add, add_sub_cancel_left] using hc.add_smul_sub_mem hy.1 hy.2 ht

/-- Remove a whole supporting edge, not just a short parallel segment.
The old supporting line for g is now supported at a singleton. -/
theorem remove_supporting_edge (hd : finrank ℝ E = 2)
    (hK : IsCompact K) (hc : Convex ℝ K) (hs : CentrallySymmetric K)
    {g : E →L[ℝ] ℝ} (hg : g ≠ 0) {b : ℝ} (hmax : ∀ x ∈ K, g x ≤ b)
    (hf : ¬{x | x ∈ K ∧ g x = b}.Subsingleton) :
    ∃ v : E, v ≠ 0 ∧ g v = 0 ∧ (edgeErosion K v).Nonempty ∧
      {x | x ∈ edgeErosion K v ∧ g x = b}.Subsingleton ∧
      K = edgeErosion K v + segment ℝ (0:E) v := by
  let F := {x | x ∈ K ∧ g x = b}
  have hF : IsCompact F := hK.inter_right (isClosed_eq g.continuous continuous_const)
  obtain ⟨r, hr, s, hs', hrs⟩ := Set.not_subsingleton_iff.mp hf
  obtain ⟨l, hl⟩ := exists_positive_form (sub_ne_zero.mpr hrs.symm)
  obtain ⟨p, hp, hpmin⟩ := hF.exists_isMinOn ⟨r, hr⟩ l.continuous.continuousOn
  obtain ⟨q, hq, hqmax⟩ := hF.exists_isMaxOn ⟨s, hs'⟩ l.continuous.continuousOn
  let v := q - p
  have hv : 0 < l v := by
    rw [map_sub] at hl
    dsimp [v]
    rw [map_sub]
    exact sub_pos.mpr ((hpmin hr).trans_lt ((sub_pos.mp hl).trans_le (hqmax hs')))
  have hn : v ≠ 0 := by intro h; rw [h, map_zero] at hv; exact (lt_irrefl _ hv)
  have hgv : g v = 0 := by dsimp [v]; rw [map_sub, hp.2, hq.2, sub_self]
  have hpe : p ∈ edgeErosion K v := ⟨hp.1, by simpa [v] using hq.1⟩
  refine ⟨v, hn, hgv, ⟨p, hpe⟩, ?_,
    edge_decomposition hd hc hs hg hn hgv hpe (fun x hx => (hmax x hx).trans_eq hp.2.symm)⟩
  have eqp : ∀ x ∈ edgeErosion K v, g x = b → x = p := by
    intro x hx ht
    have hu : l (x + v) ≤ l q := hqmax (show x + v ∈ F from ⟨hx.2, by rw [map_add, ht, hgv, add_zero]⟩)
    have hd' : l p ≤ l x := hpmin (show x ∈ F from ⟨hx.1, ht⟩)
    rw [map_add, show v = q - p from rfl, map_sub] at hu
    have he : l x = l p := le_antisymm (by linarith) hd'
    obtain ⟨a, ha⟩ := planar_kernel_span hd hg hn hgv
      (show g (x - p) = 0 by rw [map_sub, ht, hp.2, sub_self])
    have hm := congrArg l ha
    rw [map_smul, smul_eq_mul, map_sub l x p, he, sub_self] at hm
    rw [(mul_eq_zero.mp hm).resolve_right hv.ne', zero_smul] at ha
    exact sub_eq_zero.mp ha.symm
  exact fun x hx y hy => (eqp x hx.1 hx.2).trans (eqp y hy.1 hy.2).symm

end KiwiLean.R403

