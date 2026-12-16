import KiwiLean.R400.BECompactQuadrilateral
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Complex.ReImTopology

/-!
# The actual compactified BE quadrilateral is a Jordan domain

For the domain in Bergweiler–Eremenko, §7, write
`h = y - sqrt(x - x²)` for height above the lower edge. The perspective
coordinates `r = x/(1+h), s = h/(1+h)` map the closed epigraph,
with the single added infinity point, to the closed triangle
`0 ≤ r, 0 ≤ s, r + 2s ≤ 2`. The inverse in the compactified coordinate
has no singularity at the apex:
`(1-s)/(r + i*(1 + sqrt(r*(1-s)-r²)))`.

This is a topological boundary theorem, not a Riemann map or an analytic
boundary-extension theorem.
-/

namespace KiwiLean.R400.BEJordanBoundary

open Complex Set Metric Function Topology
open BECompactQuadrilateral ReflectedSlit

noncomputable section

/-- The bounded domain in the exact coordinate used by `CompactBoundaryData`. -/
def compactDomain : Set ℂ := compactify '' quadrilateral

/-- The endpoint-aware perspective triangle, with infinity at `I`. -/
def triangle : Set ℂ :=
  {q | 0 ≤ q.re} ∩ ({q | 0 ≤ q.im} ∩ {q | q.re + 2 * q.im ≤ 2})

theorem mem_interior_triangle (q : ℂ) :
    q ∈ interior triangle ↔ 0 < q.re ∧ 0 < q.im ∧ q.re + 2 * q.im < 2 := by
  let T : ℂ ≃ₜ ℂ := Homeomorph.mulRight₀ (⟨1, -2⟩ : ℂ) (by
    intro h
    have := congrArg Complex.re h
    norm_num at this)
  have reT (z : ℂ) : (T z).re = z.re + 2 * z.im := by
    change (z * (⟨1, -2⟩ : ℂ)).re = _
    rw [Complex.mul_re]
    change z.re * 1 - z.im * (-2) = _
    ring
  have pre : {q : ℂ | q.re + 2 * q.im ≤ 2} = T ⁻¹' {q : ℂ | q.re ≤ 2} := by
    ext z
    simp [reT]
  rw [triangle, interior_inter, interior_inter, pre, ← T.preimage_interior,
    Complex.interior_setOfPred_le_re, Complex.interior_setOfPred_le_im,
    Complex.interior_setOfPred_re_le]
  simp [reT]

theorem triangle_convex : Convex ℝ triangle := by
  refine (convex_halfSpace_re_ge 0).inter ((convex_halfSpace_im_ge 0).inter ?_)
  apply convex_halfSpace_le (f := fun q : ℂ => q.re + 2 * q.im) ?_ 2
  exact ⟨fun x y => by simp [Complex.add_re, Complex.add_im]; ring,
    fun c x => by simp; ring⟩

theorem triangle_isClosed : IsClosed triangle :=
  (isClosed_le continuous_const Complex.continuous_re).inter
    ((isClosed_le continuous_const Complex.continuous_im).inter (isClosed_le (by fun_prop)
      continuous_const))

theorem triangle_isBounded : Bornology.IsBounded triangle := by
  refine (isBounded_closedBall (x := (0 : ℂ)) (r := 3)).subset ?_
  intro q hq
  have hx : 0 ≤ q.re := hq.1
  have hy : 0 ≤ q.im := hq.2.1
  have hxy : q.re + 2 * q.im ≤ 2 := hq.2.2
  rw [mem_closedBall, dist_zero_right]
  have bound := norm_le_abs_re_add_abs_im q
  rw [abs_of_nonneg hx, abs_of_nonneg hy] at bound
  linarith

theorem triangle_isCompact : IsCompact triangle :=
  isCompact_iff_isClosed_bounded.2 ⟨triangle_isClosed, triangle_isBounded⟩

theorem interior_triangle_nonempty : (interior triangle).Nonempty :=
  ⟨⟨1/2, 1/2⟩, (mem_interior_triangle _).2 (by norm_num)⟩

theorem closure_interior_triangle : closure (interior triangle) = triangle := by
  rw [triangle_convex.closure_interior_eq_closure_of_nonempty_interior
      interior_triangle_nonempty, triangle_isClosed.closure_eq]

/-- Finite points of the epigraph correspond to points of the triangle other than the apex. -/
def perspective (z : ℂ) : ℂ :=
  let height := z.im - lowerHeight z.re
  ⟨z.re / (1 + height), height / (1 + height)⟩

private def unperspective (q : ℂ) : ℂ :=
  ⟨q.re / (1 - q.im), q.im / (1 - q.im) + lowerHeight (q.re / (1 - q.im))⟩

private theorem perspective_unperspective {q : ℂ} (hq : q.im < 1) :
    perspective (unperspective q) = q := by
  have h : (1 - q.im : ℝ) ≠ 0 := sub_ne_zero.mpr hq.ne'
  have e : 1 + q.im / (1 - q.im) = 1 / (1 - q.im) := by
    field_simp
    ring
  apply Complex.ext
  · simp only [perspective, unperspective, add_sub_cancel_right, e, div_div_eq_mul_div, div_one]
    field_simp
  · simp only [perspective, unperspective, add_sub_cancel_right, e, div_div_eq_mul_div, div_one]
    field_simp

private theorem unperspective_perspective {z : ℂ} (hz : 0 ≤ z.im - lowerHeight z.re) :
    unperspective (perspective z) = z := by
  let h := z.im - lowerHeight z.re
  have hn : 1 + h ≠ 0 := (show 0 < 1 + h by dsimp [h]; linarith).ne'
  have e : 1 - h / (1 + h) = 1 / (1 + h) := by
    field_simp
    ring
  have calcRe : z.re / (1+h) / (1 / (1+h)) = z.re := by field_simp
  have calcIm : h / (1+h) / (1 / (1+h)) = h := by field_simp
  apply Complex.ext
  · change z.re / (1+h) / (1-h/(1+h)) = z.re
    rw [e, calcRe]
  · change h / (1+h) / (1-h/(1+h)) +
      lowerHeight (z.re / (1+h) / (1-h/(1+h))) = z.im
    rw [e, calcRe, calcIm]
    exact sub_add_cancel _ _

private theorem unperspective_interior {q : ℂ} (hq : q ∈ interior triangle) :
    unperspective q ∈ quadrilateral := by
  have H := (mem_interior_triangle q).1 hq
  have hp : 0 < 1 - q.im := by linarith only [H.1, H.2.2]
  rw [mem_quadrilateral_iff_epigraph]
  change 0 < q.re / (1 - q.im) ∧ q.re / (1 - q.im) < 2 ∧
    lowerHeight (q.re / (1 - q.im)) <
      q.im / (1 - q.im) + lowerHeight (q.re / (1 - q.im))
  refine ⟨div_pos H.1 hp, (div_lt_iff₀ hp).2 (by linarith only [H.2.2]), ?_⟩
  linarith only [div_pos H.2.1 hp]

private theorem perspective_interior {z : ℂ} (hz : z ∈ quadrilateral) :
    perspective z ∈ interior triangle := by
  have H := (mem_quadrilateral_iff_epigraph z).1 hz
  let h := z.im - lowerHeight z.re
  have hp : 0 < h := sub_pos.mpr H.2.2
  have hd : 0 < 1+h := by linarith only [hp]
  rw [mem_interior_triangle]
  change 0 < z.re / (1+h) ∧ 0 < h / (1+h) ∧ z.re / (1+h) + 2 * (h / (1+h)) < 2
  refine ⟨div_pos H.1 hd, div_pos hp hd, ?_⟩
  rw [← mul_div_assoc, ← add_div, div_lt_iff₀ hd]
  linarith only [H.2.1]

/-- This denominator stays away from zero even at the compactification point. -/
def perspectiveDenom (q : ℂ) : ℂ :=
  ⟨q.re, 1 + Real.sqrt (q.re * (1 - q.im) - q.re ^ 2)⟩

theorem perspectiveDenom_ne_zero (q : ℂ) : perspectiveDenom q ≠ 0 := by
  intro e
  have im := congrArg Complex.im e
  change 1 + Real.sqrt (q.re * (1 - q.im) - q.re ^ 2) = 0 at im
  linarith only [im, Real.sqrt_nonneg (q.re * (1 - q.im) - q.re ^ 2)]

/-- Inverse of perspective projection, directly in the compactified coordinate. -/
def compactFromTriangle (q : ℂ) : ℂ :=
  ((1 - q.im : ℝ) : ℂ) / perspectiveDenom q

theorem continuous_compactFromTriangle : Continuous compactFromTriangle := by
  refine (Complex.continuous_ofReal.comp (continuous_const.sub Complex.continuous_im)).div ?_
    perspectiveDenom_ne_zero
  have him : Continuous (fun q : ℂ => 1 + Real.sqrt (q.re * (1 - q.im) - q.re ^ 2)) := by
    fun_prop
  exact Complex.equivRealProdCLM.symm.continuous.comp (Complex.continuous_re.prodMk him)

theorem compactFromTriangle_eq_zero (q : ℂ) :
    compactFromTriangle q = 0 ↔ q.im = 1 := by
  unfold compactFromTriangle
  rw [div_eq_zero_iff, or_iff_left (perspectiveDenom_ne_zero q), Complex.ofReal_eq_zero, sub_eq_zero]
  exact eq_comm

private theorem sqrt_perspective (x s : ℝ) (hs : 0 < s) :
    s * lowerHeight (x / s) = Real.sqrt (x*s-x^2) := by
  have e : x*s-x^2 = (s*s) * (x/s - (x/s)^2) := by
    field_simp
  rw [e, Real.sqrt_mul (mul_nonneg hs.le hs.le), Real.sqrt_mul_self hs.le]
  rfl

set_option maxHeartbeats 800000 in
private theorem compactFromTriangle_eq_compactify_unperspective {q : ℂ} (hq : q.im < 1) :
    compactFromTriangle q = compactify (unperspective q) := by
  have hs : 0 < 1 - q.im := sub_pos.mpr hq
  let s : ℝ := 1 - q.im
  have hn : s ≠ 0 := hs.ne'
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn
  have eq : (s : ℂ) * (unperspective q + I) = perspectiveDenom q := by
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.add_re, Complex.I_re, add_zero]
      change s * (q.re/s) = q.re
      field_simp
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          Complex.add_im, Complex.I_im]
      change s * (q.im/s + lowerHeight (q.re/s) + 1) =
        1 + Real.sqrt (q.re * s - q.re ^ 2)
      have sum : s * (q.im/s) = q.im := by field_simp
      rw [mul_add, mul_add, sum, sqrt_perspective _ _ hs, mul_one]
      dsimp [s]
      ring
  change (s : ℂ) / perspectiveDenom q = (unperspective q + I)⁻¹
  rw [← eq]
  exact div_mul_cancel_left₀ hsC _

theorem compactFromTriangle_injOn : InjOn compactFromTriangle triangle := by
  intro q hq r hr eq
  have qx : 0 ≤ q.re := hq.1
  have qxy : q.re + 2 * q.im ≤ 2 := hq.2.2
  have rx : 0 ≤ r.re := hr.1
  have rxy : r.re + 2 * r.im ≤ 2 := hr.2.2
  have hq₁ : q.im ≤ 1 := by linarith only [qx, qxy]
  have hr₁ : r.im ≤ 1 := by linarith only [rx, rxy]
  by_cases apex : q.im = 1
  · have rapex := (compactFromTriangle_eq_zero r).1
      (eq.symm.trans ((compactFromTriangle_eq_zero q).2 apex))
    apply Complex.ext
    · linarith only [qx, qxy, rx, rxy, apex, rapex]
    · exact apex.trans rapex.symm
  · have rapex : r.im ≠ 1 := fun e => apex ((compactFromTriangle_eq_zero q).1
      (eq.trans ((compactFromTriangle_eq_zero r).2 e)))
    have hq' := lt_of_le_of_ne hq₁ apex
    have hr' := lt_of_le_of_ne hr₁ rapex
    rw [compactFromTriangle_eq_compactify_unperspective hq',
      compactFromTriangle_eq_compactify_unperspective hr'] at eq
    have same : unperspective q = unperspective r :=
      add_right_cancel (inv_injective (show (unperspective q + I)⁻¹ =
        (unperspective r + I)⁻¹ from eq))
    simpa only [perspective_unperspective hq', perspective_unperspective hr'] using
      congrArg perspective same

theorem compactFromTriangle_image_interior :
    compactFromTriangle '' interior triangle = compactDomain := by
  ext w
  constructor
  · rintro ⟨q, hq, rfl⟩
    have h := (mem_interior_triangle q).1 hq
    have below : q.im < 1 := by linarith only [h.1, h.2.2]
    rw [compactFromTriangle_eq_compactify_unperspective below]
    exact ⟨unperspective q, unperspective_interior hq, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    have h := (mem_quadrilateral_iff_epigraph z).1 hz
    have hq := perspective_interior hz
    have r := (mem_interior_triangle _).1 hq
    have below : (perspective z).im < 1 := by linarith only [r.1, r.2.2]
    refine ⟨perspective z, hq, ?_⟩
    rw [compactFromTriangle_eq_compactify_unperspective below,
      unperspective_perspective (sub_nonneg.mpr h.2.2.le)]

theorem compactFromTriangle_image_triangle :
    compactFromTriangle '' triangle = closure compactDomain := by
  apply Subset.antisymm
  · rw [← closure_interior_triangle, ← compactFromTriangle_image_interior]
    exact image_closure_subset_closure_image continuous_compactFromTriangle
  · apply closure_minimal
    · rw [← compactFromTriangle_image_interior]
      exact image_mono interior_subset
    · exact (triangle_isCompact.image continuous_compactFromTriangle).isClosed

theorem compactDomain_isOpen : IsOpen compactDomain := by
  rw [isOpen_iff_mem_nhds]
  rintro w ⟨z, hz, rfl⟩
  have nz : compactify z ≠ 0 := by
    refine inv_ne_zero fun e => ?_
    have im := congrArg Complex.im e
    simp only [Complex.add_im, Complex.I_im, Complex.zero_im] at im
    have pos : 0 < z.im := hz.1
    linarith only [im, pos]
  let undo (u : ℂ) : ℂ := u⁻¹ - I
  have value : undo (compactify z) = z := by simp [undo, compactify]
  have cont : ContinuousAt undo (compactify z) :=
    (continuousAt_inv₀ nz).sub continuousAt_const
  have near : ∀ᶠ u in 𝓝 (compactify z), undo u ∈ quadrilateral :=
    cont (quadrilateral_isOpen.mem_nhds (value.symm ▸ hz))
  exact near.mono fun u hu => ⟨undo u, hu, by simp [undo, compactify]⟩

/-- The three perspective sides are exactly the frontier, not just
a curve contained in the closure. -/
theorem compactFromTriangle_image_frontier :
    compactFromTriangle '' frontier triangle = frontier compactDomain := by
  rw [frontier, frontier, triangle_isClosed.closure_eq, compactDomain_isOpen.interior_eq,
    compactFromTriangle_injOn.image_sdiff, inter_eq_right.mpr interior_subset,
    compactFromTriangle_image_triangle, compactFromTriangle_image_interior]

/-- The actual compactified target has a frontier homeomorphic to the unit circle. -/
theorem compactDomain_jordan_frontier :
    Nonempty ((Metric.sphere (0 : ℂ) 1) ≃ₜ frontier compactDomain) := by
  obtain ⟨H, -, -, hH⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    triangle_convex interior_triangle_nonempty triangle_isBounded
  let T : (Metric.sphere (0 : ℂ) 1) ≃ₜ frontier triangle :=
    ((H.image (frontier triangle)).trans (Homeomorph.setCongr hH)).symm
  have sub : frontier triangle ⊆ triangle := by
    simpa only [triangle_isClosed.closure_eq] using (frontier_subset_closure (s := triangle))
  have J : Set.BijOn compactFromTriangle (frontier triangle) (frontier compactDomain) := by
    rw [← compactFromTriangle_image_frontier]
    exact ⟨mapsTo_image _ _, compactFromTriangle_injOn.mono sub, surjOn_image _ _⟩
  let C : CompactSpace (frontier triangle) :=
    isCompact_iff_compactSpace.mp (triangle_isCompact.of_isClosed_subset isClosed_frontier sub)
  let f := J.1.restrict compactFromTriangle _ _
  have cont : Continuous f := continuous_compactFromTriangle.continuousOn.mapsToRestrict J.1
  exact ⟨T.trans ((Equiv.ofBijective f J.bijective).toHomeomorphOfContinuousClosed
    cont cont.isClosedMap)⟩

/-- The four literal boundary marks: `0,1,2,∞` in the old target are
the three bottom marks and the apex in the perspective triangle. -/
theorem compactFromTriangle_marks :
    compactFromTriangle 0 = (I : ℂ)⁻¹ ∧
    compactFromTriangle 1 = (1 + I : ℂ)⁻¹ ∧
    compactFromTriangle 2 = (2 + I : ℂ)⁻¹ ∧
    compactFromTriangle I = 0 := by
  refine ⟨?_, ?_, ?_, (compactFromTriangle_eq_zero I).2 I_im⟩
  · rw [compactFromTriangle_eq_compactify_unperspective (q := 0) (by norm_num)]
    have eq : unperspective 0 = 0 := by
      apply Complex.ext <;> simp [unperspective, lowerHeight]
    simp [eq, compactify]
  · rw [compactFromTriangle_eq_compactify_unperspective (q := 1) (by norm_num)]
    have eq : unperspective 1 = 1 := by
      apply Complex.ext <;> simp [unperspective, lowerHeight]
    rw [eq, compactify]
  · rw [compactFromTriangle_eq_compactify_unperspective (q := 2) (by norm_num)]
    have eq : unperspective 2 = 2 := by
      apply Complex.ext <;> norm_num [unperspective, lowerHeight, Real.sqrt_eq_zero_of_nonpos]
    rw [eq, compactify]

end

end KiwiLean.R400.BEJordanBoundary
