import KiwiLean.R403Polytope

/-!
# R403: from polytopality to finitely many supporting inequalities

The polar is taken about an interior point and is one-sided: f(x-c) ≤ 1,
not |f(x-c)| ≤ 1. Its radial cones are closed because there are only finitely
many constraints. Applying the proved §2 criterion to this polar and then
separating points gives a halfspace description without a symmetry assumption.
-/

open Filter Set Topology Metric
noncomputable section
namespace KiwiLean.R403

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K V : Set E} {c : E}

/-- One-sided polar about c. -/
def dualBody (K : Set E) (c : E) : Set (E →L[ℝ] ℝ) :=
  {f | ∀ x ∈ K, f (x - c) ≤ 1}

private lemma convex_eval_le (x : E) (b : ℝ) :
    Convex ℝ {f : E →L[ℝ] ℝ | f x ≤ b} := by
  intro f hf g hg a d ha hd had
  change a * f x + d * g x ≤ b
  calc
    _ ≤ a * b + d * b := add_le_add (mul_le_mul_of_nonneg_left hf ha)
      (mul_le_mul_of_nonneg_left hg hd)
    _ = b := by rw [← add_mul, had, one_mul]

lemma convex_dualBody (K : Set E) (c : E) : Convex ℝ (dualBody K c) := by
  intro f hf g hg a d ha hd had x hx
  exact convex_eval_le (x - c) 1 (hf x hx) (hg x hx) ha hd had

lemma closed_dualBody (K : Set E) (c : E) : IsClosed (dualBody K c) := by
  unfold dualBody
  simp only [Set.ofPred_forall]
  exact isClosed_biInter fun x _ ↦
    isClosed_le (show Continuous (fun f : E →L[ℝ] ℝ ↦ f (x - c)) by fun_prop) continuous_const

lemma compact_dualBody [FiniteDimensional ℝ E] (hc : c ∈ interior K) :
    IsCompact (dualBody K c) := by
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (mem_interior_iff_mem_nhds.mp hc)
  refine (isCompact_closedBall (0 : E →L[ℝ] ℝ) (1 / r)).of_isClosed_subset (closed_dualBody K c) ?_
  intro f hf
  rw [mem_closedBall, dist_zero_right]
  have hbound (x : E) (hx : ‖x‖ = 1) : f x ≤ 1 / r := by
    have hmem : c + r • x ∈ closedBall c r := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul_of_nonneg hr.le, hx, mul_one]
    have h := hf _ (hball hmem)
    rw [add_sub_cancel_left, map_smul, smul_eq_mul] at h
    rw [le_div_iff₀ hr, mul_comm]
    exact h
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) ?_
  intro x hx
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by simpa only [map_neg, neg_le] using hbound (-x) (by rwa [norm_neg]), hbound x hx⟩

lemma mem_dualBody_iff (hull : convexHull ℝ V = K) (f : E →L[ℝ] ℝ) :
    f ∈ dualBody K c ↔ ∀ v ∈ V, f (v - c) ≤ 1 := by
  subst K
  refine ⟨fun h v hv ↦ h v (subset_convexHull ℝ V hv), ?_⟩
  intro h x hx
  have hc : Convex ℝ {x | f x ≤ 1 + f c} :=
    convex_halfSpace_le (show IsLinearMap ℝ ⇑f from ⟨map_add f, map_smul f⟩) _
  have hs : V ⊆ {x | f x ≤ 1 + f c} := by
    intro v hv
    have h' := h v hv
    rwa [map_sub, sub_le_iff_le_add] at h'
  rw [map_sub, sub_le_iff_le_add]
  exact convexHull_min hs hc hx

/-- A direction in the closure meets every active inequality. Each inactive
one remains valid for sufficiently small steps; finiteness synchronizes them. -/
theorem dual_radial_closed (hV : V.Finite) (hull : convexHull ℝ V = K)
    {f : E →L[ℝ] ℝ} (hf : f ∈ dualBody K c) : IsClosed (radial (dualBody K c) f) := by
  apply isClosed_of_closure_subset
  intro g hg
  have h : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ v ∈ V, (f + t • g) (v - c) ≤ 1 := by
    rw [eventually_all_finite hV]
    intro v hv
    have hfv := (mem_dualBody_iff hull f).mp hf v hv
    rcases hfv.eq_or_lt with heq | hlt
    · have hsub : radial (dualBody K c) f ⊆ {h | h (v - c) ≤ 0} := by
        rintro h ⟨s, hs, hh⟩
        have hle := (mem_dualBody_iff hull _).mp hh v hv
        change f (v - c) + s * h (v - c) ≤ 1 at hle
        rw [heq, add_le_iff_nonpos_right] at hle
        exact nonpos_of_mul_nonpos_right hle hs
      have hclosed : IsClosed {h : E →L[ℝ] ℝ | h (v - c) ≤ 0} :=
        isClosed_le (by fun_prop) continuous_const
      have hgv : g (v - c) ≤ 0 := closure_minimal hsub hclosed hg
      filter_upwards [eventually_mem_nhdsWithin] with t ht
      change f (v - c) + t * g (v - c) ≤ 1
      rw [heq, add_le_iff_nonpos_right]
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht) hgv
    · have hc : ContinuousAt (fun t : ℝ ↦ f (v - c) + t * g (v - c)) 0 := by fun_prop
      exact ((hc.eventually_lt (continuousAt_const (y := (1 : ℝ))) (by simpa using hlt)).filter_mono
        nhdsWithin_le_nhds).mono fun _ ht ↦ ht.le
  obtain ⟨t, hv, ht⟩ := (h.and eventually_mem_nhdsWithin).exists
  exact ⟨t, ht, (mem_dualBody_iff hull _).mpr hv⟩

/-- A finite convex hull with interior is the intersection of finitely
many halfspaces. The linear forms are normalized at c, so zero constraints
do not cause an interior-boundary ambiguity. -/
theorem finite_halfspaces [FiniteDimensional ℝ E] (hV : V.Finite)
    (hull : convexHull ℝ V = K) (hc : c ∈ interior K) :
    ∃ G : Set (E →L[ℝ] ℝ), G.Finite ∧
      ∀ x, x ∈ K ↔ ∀ g ∈ G, g (x - c) ≤ 1 := by
  have hcompact := compact_dualBody hc
  obtain ⟨G, hG, hdual⟩ := polytope_of_radial_closed hcompact (convex_dualBody K c)
    (fun _ hf ↦ dual_radial_closed hV hull hf)
  refine ⟨G, hG, fun x ↦ ⟨?_, ?_⟩⟩
  · intro hx g hg
    have hmem : g ∈ dualBody K c := hdual ▸ subset_convexHull ℝ G hg
    exact hmem x hx
  · intro hx
    by_contra hn
    have hK : Convex ℝ K := hull ▸ convex_convexHull ℝ V
    have hcl : IsClosed K := hull ▸ hV.isClosed_convexHull ℝ
    obtain ⟨l, b, hb, hbx⟩ := geometric_hahn_banach_closed_point hK hcl hn
    have hpos : 0 < b - l c := sub_pos.mpr (hb _ (interior_subset hc))
    let g : E →L[ℝ] ℝ := (b - l c)⁻¹ • l
    have hg : g ∈ dualBody K c := by
      intro y hy
      change (b - l c)⁻¹ * l (y - c) ≤ 1
      rw [map_sub, inv_mul_le_iff₀ hpos, mul_one]
      exact sub_le_sub (hb y hy).le (le_refl _)
    have hsub : dualBody K c ⊆ {f : E →L[ℝ] ℝ | f (x - c) ≤ 1} := by
      rw [← hdual]
      exact convexHull_min (fun f hf ↦ hx f hf) (convex_eval_le _ _)
    have hle : (b - l c)⁻¹ * l (x - c) ≤ 1 := hsub hg
    rw [map_sub, inv_mul_le_iff₀ hpos, mul_one] at hle
    linarith

#print axioms dual_radial_closed
#print axioms finite_halfspaces

end KiwiLean.R403
