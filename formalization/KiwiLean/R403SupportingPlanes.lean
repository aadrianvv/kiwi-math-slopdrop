import KiwiLean.R403Halfspaces
import KiwiLean.R403FacetExchange

/-!
# R403: paired supporting facets directly from the stationary comparison

A patch in a supporting plane is expressed by the neighborhood condition
on the kernel of its normal functional. We first obtain the exact finite
slab description from the halfspace representation, and then apply §3.
No finite hull, list of facets or halfspace description is an input to
`paired_support_of_stationary`.
-/

open Filter Set Topology MeasureTheory TopologicalSpace
noncomputable section
namespace KiwiLean.R403

variable {E L ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {K : Set E} {p q c x : E} {f g : E →L[ℝ] ℝ}

/-- The supporting plane of normal f through p contains an open patch of
K around p, relative to that plane. -/
def Patch (K : Set E) (f : E →L[ℝ] ℝ) (p : E) : Prop :=
  ∀ᶠ v in 𝓝 (0 : E), f v = 0 → p + v ∈ K

private lemma strict_local {b : ℝ} (hd : ∃ d, 0 < g d)
    (h : ∀ᶠ y in 𝓝 x, g y ≤ b) : g x < b := by
  obtain ⟨d, hd⟩ := hd
  have ht : Tendsto (fun t : ℝ ↦ x + t • d) (𝓝 0) (𝓝 x) := by
    simpa using (show Continuous (fun t : ℝ ↦ x + t • d) by fun_prop).tendsto 0
  obtain ⟨t, hpos, ht'⟩ := (ht.eventually h).exists_gt
  rw [map_add, map_smul, smul_eq_mul] at ht'
  exact (lt_add_of_pos_right _ (mul_pos hpos hd)).trans_le ht'

private lemma inward_neg (hf : ∃ d, 0 < f d) : ∃ d, 0 < (-f) d := by
  obtain ⟨d, hd⟩ := hf
  exact ⟨-d, by simpa using hd⟩

namespace Slab

variable (W : Slab E L ι)

/-- Closed version of the finite inequality description. It treats the
two parallel supports separately, even if the upper support is not a facet. -/
def ClosedDescription (K : Set E) : Prop :=
  ∀ x, W.p + x ∈ K ↔ 0 ≤ W.height x ∧ W.height x ≤ W.width ∧
    ∀ i, W.wall i x ≤ W.cap i

lemma transverse_pos (i : ι) : ∃ d, W.height d = 0 ∧ 0 < W.wall i d := by
  obtain ⟨d, hd⟩ := W.transverse i
  rcases lt_or_gt_of_ne hd with h | h
  · exact ⟨-W.tangent d, by rw [map_neg, W.parallel, neg_zero], by rwa [map_neg, neg_pos]⟩
  · exact ⟨W.tangent d, W.parallel d, h⟩

lemma lower_clear (hK : W.ClosedDescription K) (hp : Patch K W.height W.p) : W.clear 0 := by
  intro i
  obtain ⟨d, hd, hd'⟩ := W.transverse_pos i
  have ht : Tendsto (fun t : ℝ ↦ t • d) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun t : ℝ ↦ t • d) by fun_prop).tendsto 0
  obtain ⟨t, ht', h⟩ := (ht.eventually hp).exists_gt
  have hle := ((hK _).mp (h (by rw [map_smul, hd, smul_zero]))).2.2 i
  rw [map_smul, smul_eq_mul] at hle
  rw [map_zero]
  exact (mul_pos ht' hd').trans_le hle

variable [Finite ι]

lemma eventually_clear (hx : W.clear x) : ∀ᶠ y in 𝓝 x, W.clear y := by
  unfold clear
  rw [eventually_all]
  exact fun i ↦ (W.wall i).continuous.continuousAt.eventually_lt continuousAt_const (hx i)

lemma describes_of_closed (hK : W.ClosedDescription K) : W.Describes K := by
  intro x
  constructor
  · intro hx
    have ht : Tendsto (fun y ↦ W.p + y) (𝓝 x) (𝓝 (W.p + x)) :=
      (continuous_const.add continuous_id).tendsto x
    have h : ∀ᶠ y in 𝓝 x, 0 ≤ W.height y ∧ W.height y ≤ W.width ∧
        ∀ i, W.wall i y ≤ W.cap i :=
      (ht.eventually (mem_interior_iff_mem_nhds.mp hx)).mono fun _ hy ↦ (hK _).mp hy
    refine ⟨?_, strict_local W.inward (h.mono fun _ hy ↦ hy.2.1), fun i ↦ ?_⟩
    · have hneg : ∀ᶠ y in 𝓝 x, (-W.height) y ≤ 0 := h.mono fun _ hy ↦ by
        simpa using hy.1
      simpa using strict_local (inward_neg W.inward) hneg
    · obtain ⟨d, -, hd⟩ := W.transverse_pos i
      exact strict_local ⟨d, hd⟩ (h.mono fun _ hy ↦ hy.2.2 i)
  · rintro ⟨hl, hu, hc⟩
    have ht : Tendsto (fun z ↦ z - W.p) (𝓝 (W.p + x)) (𝓝 x) := by
      simpa using (show Continuous (fun z ↦ z - W.p) by fun_prop).tendsto (W.p + x)
    have h : ∀ᶠ y in 𝓝 x, W.p + y ∈ K := by
      filter_upwards [continuousAt_const.eventually_lt W.height.continuous.continuousAt hl,
        W.height.continuous.continuousAt.eventually_lt continuousAt_const hu,
        W.eventually_clear hc] with y hlo hup hcl
      exact (hK y).mpr ⟨hlo.le, hup.le, fun i ↦ (hcl i).le⟩
    exact mem_interior_iff_mem_nhds.mpr ((ht.eventually h).mono fun _ hz ↦ by rw [add_sub_cancel] at hz; exact hz)

lemma upper_patch (hK : W.ClosedDescription K) (hx : W.height x = W.width) (hx' : W.clear x) :
    W.p + x ∈ K ∧ Patch K W.height (W.p + x) := by
  refine ⟨(hK x).mpr ⟨W.pos.le.trans hx.ge, hx.le, fun i ↦ (hx' i).le⟩, ?_⟩
  have ht : Tendsto (fun v ↦ x + v) (𝓝 0) (𝓝 x) := by
    simpa using (show Continuous (fun v ↦ x + v) by fun_prop).tendsto 0
  filter_upwards [ht.eventually (W.eventually_clear hx')] with v hv
  intro hzero
  rw [add_assoc, hK, map_add, hzero, add_zero, hx]
  exact ⟨W.pos.le, le_rfl, fun i ↦ (hv i).le⟩

end Slab

/-- A wall constant on the level sets of f contributes no further
constraint between the two supports: interpolate on the support chord. -/
private lemma redundant_wall (hK : Convex ℝ K) (hp : p ∈ K) (hq : q ∈ K)
    (hpq : f p < f q) (hg : ∀ y ∈ K, g (y - c) ≤ 1)
    (hpar : ¬∃ d : f.ker, g d ≠ 0) (hl : f p ≤ f x) (hu : f x ≤ f q) :
    g (x - c) ≤ 1 := by
  let t := (f x - f p) / (f q - f p)
  have hw := sub_pos.mpr hpq
  have ht : t ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hl) hw.le, (div_le_one hw).mpr (sub_le_sub hu le_rfl)⟩
  let y := p + t • (q - p)
  have hy : y ∈ K := hK.add_smul_sub_mem hp hq ht
  have hf : f (x - y) = 0 := by
    unfold y t
    rw [map_sub, map_add, map_smul, smul_eq_mul, map_sub, div_mul_cancel₀ _ hw.ne',
      add_sub_cancel, sub_self]
  have hzero : g (x - y) = 0 := by
    by_contra hn
    exact hpar ⟨⟨x - y, hf⟩, hn⟩
  rw [map_sub, sub_eq_zero] at hzero
  rw [map_sub, hzero, ← map_sub]
  exact hg y hy

private def transverseWalls (f : E →L[ℝ] ℝ) (G : Set (E →L[ℝ] ℝ)) :=
  {g ∈ G | ∃ d : f.ker, g d ≠ 0}

private def supportSlab (f : E →L[ℝ] ℝ) (G : Set (E →L[ℝ] ℝ)) (c p q : E)
    (hf : ∃ d, 0 < f d) (hpq : f p < f q) :
    Slab E f.ker (transverseWalls f G) where
  p := p
  tangent := f.ker.subtypeL
  height := f
  parallel := fun s ↦ s.property
  inward := hf
  width := f q - f p
  pos := sub_pos.mpr hpq
  wall := fun i ↦ i.val
  cap := fun i ↦ 1 - i.val (p - c)
  transverse := fun i ↦ i.property.2

private lemma supportSlab_closed {G : Set (E →L[ℝ] ℝ)}
    (hG : ∀ x, x ∈ K ↔ ∀ g ∈ G, g (x - c) ≤ 1)
    (hK : Convex ℝ K) (hp : p ∈ K) (hq : q ∈ K)
    (hl : ∀ y ∈ K, f p ≤ f y) (hu : ∀ y ∈ K, f y ≤ f q)
    (hf : ∃ d, 0 < f d) (hpq : f p < f q) :
    (supportSlab f G c p q hf hpq).ClosedDescription K := by
  intro x
  change p + x ∈ K ↔ 0 ≤ f x ∧ f x ≤ f q - f p ∧
    ∀ i : transverseWalls f G, i.val x ≤ 1 - i.val (p - c)
  constructor
  · intro hx
    have h₁ := hl _ hx
    have h₂ := hu _ hx
    rw [map_add] at h₁ h₂
    refine ⟨by linarith, by linarith, fun i ↦ ?_⟩
    have h := (hG _).mp hx i.val i.property.1
    rw [map_sub, map_add] at h
    rw [map_sub]
    linarith
  · rintro ⟨h₁, h₂, h⟩
    apply (hG _).mpr
    intro g hg
    by_cases htr : ∃ d : f.ker, g d ≠ 0
    · have hi : g x ≤ 1 - g (p - c) := h ⟨g, hg, htr⟩
      rw [map_sub] at hi
      rw [map_sub, map_add]
      linarith
    · exact redundant_wall hK hp hq hpq (fun y hy ↦ (hG y).mp hy _ hg) htr
        (by rw [map_add]; linarith) (by rw [map_add]; linarith)


variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    [SeparableSpace H] {P : Set E → H →L[ℂ] H} {M : E → H →L[ℂ] H} {γ : ℝ}

/-- The stationary comparison implies that *every* supporting hyperplane
carrying a relatively open patch of K has a distinct parallel supporting
hyperplane on the opposite side carrying such a patch. No halfspaces,
finite hull, or a.e. plane estimates are assumed. -/
theorem paired_support_of_stationary
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (hK : Convex ℝ K) (hc : IsCompact K) (ho : (interior K).Nonempty)
    (hP : Spectral P) (hatom : ∃ v, v ≠ 0 ∧ P {0} v = v)
    (hM : Continuous M) (hid : ∀ z x, M z (M z x) = M z x)
    (hγ : 0 ≤ γ) (hlt : γ < 1)
    (hcmp : ∀ᵐ z ∂μ, ‖P (cutoff K z) - M z‖ ≤ γ)
    (hf : ∃ d, 0 < f d) (hp : p ∈ K) (hl : ∀ y ∈ K, f p ≤ f y) (hpatch : Patch K f p) :
    ∃ r ∈ K, f p < f r ∧ (∀ y ∈ K, f y ≤ f r) ∧ Patch K f r := by
  obtain ⟨V, hV, hull⟩ := polytope_of_stationary μ hK hc ho hP hatom hM hid hγ hlt hcmp
  obtain ⟨c, hc'⟩ := ho
  obtain ⟨G, hfin, hG⟩ := finite_halfspaces hV hull hc'
  obtain ⟨q, hq, hmax⟩ := hc.exists_isMaxOn ⟨p, hp⟩ f.continuous.continuousOn
  have hu : ∀ y ∈ K, f y ≤ f q := fun _ hy ↦ hmax hy
  have hpc : f p < f c := by
    have h : ∀ᶠ y in 𝓝 c, (-f) y ≤ -f p :=
      (show ∀ᶠ y in 𝓝 c, y ∈ K from mem_interior_iff_mem_nhds.mp hc').mono
        fun y hy ↦ neg_le_neg (hl y hy)
    simpa using strict_local (inward_neg hf) h
  have hpq := hpc.trans_le (hu c (interior_subset hc'))
  let W := supportSlab f G c p q hf hpq
  let : Finite (transverseWalls f G) := (hfin.sep _).to_subtype
  have hw : W.ClosedDescription K := supportSlab_closed hG hK hp hq hl hu hf hpq
  have hlow : ∃ s, W.clear (W.tangent s) :=
    ⟨0, by rw [map_zero]; exact W.lower_clear hw hpatch⟩
  obtain ⟨x, hx, hx'⟩ := W.opposite_face_of_stationary μ Measure.addHaar
    (W.describes_of_closed hw) hP hatom hM hid hγ hlt hcmp hlow
  obtain ⟨hr, hpatch'⟩ := W.upper_patch hw hx hx'
  change f x = f q - f p at hx
  have hfx : f (p + x) = f q := by rw [map_add, hx, add_sub_cancel]
  exact ⟨p + x, hr, hpq.trans_eq hfx.symm, fun y hy ↦ (hu y hy).trans hfx.ge, hpatch'⟩

#print axioms Slab.describes_of_closed
#print axioms paired_support_of_stationary

end KiwiLean.R403

namespace KiwiLean.R403

universe u

/-- Expose the finite slab in the actual kernel coordinates of any nonzero
normal. The distinguished points may lie on lower-dimensional support faces. -/
theorem exists_support_slab {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {V K : Set E} (hV : V.Finite) (hull : convexHull ℝ V = K)
    (hK : Convex ℝ K) (ho : (interior K).Nonempty)
    {f : E →L[ℝ] ℝ} (hf : f ≠ 0) {p q : E} (hp : p ∈ K) (hq : q ∈ K)
    (hl : ∀ y ∈ K, f p ≤ f y) (hu : ∀ y ∈ K, f y ≤ f q) :
    ∃ (ι : Type u) (_ : Finite ι) (S : Slab E f.ker ι),
      S.ClosedDescription K ∧ S.p = p ∧ S.tangent = f.ker.subtypeL ∧
      S.height = f ∧ S.height (q - p) = S.width := by
  obtain ⟨c, hc⟩ := ho
  obtain ⟨G, hfin, hG⟩ := finite_halfspaces hV hull hc
  have hd : ∃ d, 0 < f d := by
    by_contra! h
    apply hf
    ext x
    have := h (-x)
    rw [map_neg] at this
    exact le_antisymm (h x) (neg_nonpos.mp this)
  have hpc : f p < f c := by
    have h : ∀ᶠ y in 𝓝 c, (-f) y ≤ -f p :=
      (show ∀ᶠ y in 𝓝 c, y ∈ K from mem_interior_iff_mem_nhds.mp hc).mono
        fun y hy ↦ neg_le_neg (hl y hy)
    simpa using strict_local (inward_neg hd) h
  have hpq := hpc.trans_le (hu c (interior_subset hc))
  exact ⟨transverseWalls f G, (hfin.sep _).to_subtype, supportSlab f G c p q hd hpq,
    supportSlab_closed hG hK hp hq hl hu hd hpq, rfl, rfl, rfl, map_sub f q p⟩

#print axioms exists_support_slab
end KiwiLean.R403
