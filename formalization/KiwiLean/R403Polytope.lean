import KiwiLean.R403Stationary
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
## Closed radial cones force a finite convex hull

We prove the direction of Shapiro–Nemirovski, *Duality of linear conic problems*,
Lemma 1, needed in R403. Rather than use a polyhedral description of the slice,
we induct directly on local agreement with the radial cone. Compactness of the
unit directions makes agreement uniform and isolates the extreme points.
-/

open Filter Set Topology Metric
noncomputable section
namespace KiwiLean.R403

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {p q v d : E} {K : Set E}

lemma radial_smul (hv : v ∈ radial K p) {c : ℝ} (hc : 0 < c) : c • v ∈ radial K p := by
  obtain ⟨t, ht, h⟩ := hv
  refine ⟨t / c, div_pos ht hc, ?_⟩
  rwa [smul_smul, div_mul_cancel₀ _ hc.ne']

lemma radial_short (hK : Convex ℝ K) (hp : p ∈ K) {a : ℝ} (ha : 0 < a) (hv : p + a • v ∈ K)
    {t : ℝ} (ht : 0 ≤ t) (hta : t ≤ a) : p + t • v ∈ K := by
  have hm := hK.add_smul_mem hp hv
    (show t / a ∈ Icc (0 : ℝ) 1 from ⟨div_nonneg ht ha.le, (div_le_one ha).mpr hta⟩)
  rwa [smul_smul, div_mul_cancel₀ _ ha.ne'] at hm

/-- At the midpoint `q` of a chord from `p`, any feasible direction toward `p + v`
gives a feasible direction `p + v - q`, even if `p + v` itself is not in K. -/
lemma radial_from_midpoint (hK : Convex ℝ K) (hp : p ∈ K)
    (hq : (2 : ℝ) • q - p ∈ K) (hv : v ∈ radial K p) : p + v - q ∈ radial K q := by
  obtain ⟨t, ht, ht'⟩ := hv
  have hm : q + (t / 2) • v ∈ K := by
    have := hK hq ht' (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    convert this using 1
    module
  let c := (1 + t / 2)⁻¹
  have hc : 0 < c := by unfold c; positivity
  have hsum : c + c * (t / 2) = 1 := by
    rw [← mul_one_add]
    exact inv_mul_cancel₀ (by positivity)
  have hc' : 0 < c * (t / 2) := mul_pos hc (by positivity)
  refine ⟨c * (t / 2), hc', ?_⟩
  convert hK hm hp hc.le hc'.le hsum using 1
  calc
    _ = (c + c * (t / 2)) • q + (c * (t / 2)) • (p + v - q) := by rw [hsum, one_smul]
    _ = _ := by module

private def slice (K : Set E) (f : E →L[ℝ] ℝ) (q : E) : Set E := {x ∈ K | f x = f q}

private lemma convex_slice (hK : Convex ℝ K) (f : E →L[ℝ] ℝ) (q : E) :
    Convex ℝ (slice K f q) := by
  intro x hx y hy a b ha hb hab
  refine ⟨hK hx.1 hy.1 ha hb hab, ?_⟩
  rw [map_add, map_smul, map_smul, hx.2, hy.2, ← add_smul, hab, one_smul]

private lemma radial_slice {f : E →L[ℝ] ℝ} {x : E} (hx : x ∈ slice K f q) :
    radial (slice K f q) x = radial K x ∩ {v | f v = 0} := by
  ext v
  constructor
  · rintro ⟨t, ht, hv, hf⟩
    refine ⟨⟨t, ht, hv⟩, ?_⟩
    change f (x + t • v) = f q at hf
    rw [map_add, hx.2, map_smul, smul_eq_mul] at hf
    exact (mul_eq_zero.mp (add_eq_left.mp hf)).resolve_left ht.ne'
  · rintro ⟨⟨t, ht, hv⟩, hf⟩
    refine ⟨t, ht, hv, ?_⟩
    change f v = 0 at hf
    rw [map_add, map_smul, hf, smul_zero, add_zero, hx.2]

private def LocalCone (K : Set E) (p : E) : Prop :=
  ∀ᶠ x in 𝓝 p, x - p ∈ radial K p → x ∈ K

/-- Project nearby directions to a lower-dimensional slice through the
midpoint of a feasible chord. The projection is continuous at `d`. -/
private lemma slice_enters (hK : Convex ℝ K) (hp : p ∈ K)
    {f : E →L[ℝ] ℝ} (hf : f d = 1)
    {a : ℝ} (ha : 0 < a) (hd : p + (2 * a) • d ∈ K)
    (hloc : LocalCone (slice K f (p + a • d)) (p + a • d)) :
    ∀ᶠ v in 𝓝 d, v ∈ radial K p → p + (a / f v) • v ∈ K := by
  let q := p + a • d
  have hq : q ∈ slice K f q :=
    ⟨radial_short hK hp (by positivity) hd ha.le (by linarith), rfl⟩
  have hx : (2 : ℝ) • q - p ∈ K := by
    convert hd using 1
    unfold q
    module
  have hcont : ContinuousAt (fun v ↦ p + (a / f v) • v) d := by
    have hne : f d ≠ 0 := by rw [hf]; norm_num
    fun_prop (disch := assumption)
  have ht : Tendsto (fun v ↦ p + (a / f v) • v) (𝓝 d) (𝓝 q) := by
    simpa [q, hf] using hcont.tendsto
  have hpos : ∀ᶠ v in 𝓝 d, 0 < f v := f.continuous.continuousAt
    (Ioi_mem_nhds (by rw [hf]; norm_num : 0 < f d))
  filter_upwards [ht.eventually hloc, hpos] with v hloc' hv
  intro hv'
  suffices p + (a / f v) • v ∈ slice K f q from this.1
  apply hloc'
  rw [radial_slice hq]
  refine ⟨radial_from_midpoint hK hp hx (radial_smul hv' (div_pos ha hv)), ?_⟩
  change f (p + (a / f v) • v - (p + a • d)) = 0
  rw [map_sub, map_add, map_smul, map_add, map_smul, hf, smul_eq_mul, smul_eq_mul,
    div_mul_cancel₀ _ hv.ne', mul_one, sub_self]

/-- Around a unit feasible direction, local conicality in the transverse
slice gives a common short length for all nearby feasible directions. -/
private lemma short_near_direction (hK : Convex ℝ K) (hp : p ∈ K)
    {f : E →L[ℝ] ℝ} (hf : f d = 1)
    {a : ℝ} (ha : 0 < a) (hd : p + (2 * a) • d ∈ K)
    (hloc : LocalCone (slice K f (p + a • d)) (p + a • d)) :
    ∀ᶠ z : E × E in 𝓝 (p, d), z.2 ∈ radial K p → p + ‖z.1 - p‖ • z.2 ∈ K := by
  have hne : f (p, d).2 ≠ 0 := by simp [hf]
  have h₁ : ContinuousAt (fun z : E × E ↦ ‖z.1 - p‖) (p, d) := by fun_prop
  have h₂ : ContinuousAt (fun z : E × E ↦ a / f z.2) (p, d) := by
    fun_prop (disch := assumption)
  have hlt : ∀ᶠ z : E × E in 𝓝 (p, d), ‖z.1 - p‖ < a / f z.2 :=
    h₁.eventually_lt h₂ (by simpa [hf] using ha)
  have hend := (continuousAt_snd (p := (p, d))).tendsto.eventually
    (slice_enters hK hp hf ha hd hloc)
  filter_upwards [hlt, hend] with z hz hz'
  intro hrad
  exact radial_short hK hp ((norm_nonneg _).trans_lt hz) (hz' hrad) (norm_nonneg _) hz.le

variable [FiniteDimensional ℝ E]

/-- Induct on the dimension of any subspace containing all differences of
points of K. If there are no unit feasible directions, the uniform assertion
is vacuous, including in dimension zero. -/
private lemma localCone_all (m : ℕ) {L : Submodule ℝ E} (hL : Module.finrank ℝ L = m)
    (hsub : ∀ x ∈ K, ∀ y ∈ K, x - y ∈ L)
    (hK : Convex ℝ K) (hr : ∀ x ∈ K, IsClosed (radial K x)) (hp : p ∈ K) :
    LocalCone K p := by
  induction m using Nat.strong_induction_on generalizing L K p with
  | h m ih =>
    let : ProperSpace E := FiniteDimensional.proper ℝ E
    have hc := (isCompact_sphere (0 : E) 1).inter_right (hr p hp)
    have hu : ∀ᶠ x in 𝓝 p, ∀ d ∈ sphere (0 : E) 1 ∩ radial K p,
        d ∈ radial K p → p + ‖x - p‖ • d ∈ K := by
      refine hc.eventually_forall_of_forall_eventually ?_
      rintro d ⟨hd, t, ht, htd⟩
      have hd' := mem_sphere_zero_iff_norm.mp hd
      obtain ⟨f, -, hf⟩ := exists_dual_vector ℝ d (by simp [hd'])
      have hf' : f d = 1 := by simpa [hd'] using hf
      let a := t / 2
      have ha : 0 < a := half_pos ht
      have hd2 : p + (2 * a) • d ∈ K := by rwa [show 2 * a = t by unfold a; ring]
      let q := p + a • d
      have hq : q ∈ K := radial_short hK hp ht htd ha.le (by unfold a; linarith)
      let L' := L ⊓ LinearMap.ker f.toLinearMap
      have hlt : L' < L := by
        refine lt_of_le_not_ge inf_le_left ?_
        intro hle
        have hv : t • d ∈ L := by simpa only [add_sub_cancel_left] using hsub _ htd _ hp
        have hzero : f (t • d) = 0 := (hle hv).2
        rw [map_smul, hf', smul_eq_mul, mul_one] at hzero
        exact ht.ne' hzero
      have hdim : Module.finrank ℝ L' < m := hL ▸ Submodule.finrank_lt_finrank_of_lt hlt
      have hsub' : ∀ x ∈ slice K f q, ∀ y ∈ slice K f q, x - y ∈ L' := by
        intro x hx y hy
        refine ⟨hsub x hx.1 y hy.1, ?_⟩
        change f (x - y) = 0
        rw [map_sub, hx.2, hy.2, sub_self]
      have hr' : ∀ x ∈ slice K f q, IsClosed (radial (slice K f q) x) := by
        intro x hx
        rw [radial_slice hx]
        exact (hr x hx.1).inter (isClosed_eq f.continuous continuous_const)
      have hloc : LocalCone (slice K f q) q :=
        ih _ hdim rfl hsub' (convex_slice hK f q) hr' ⟨hq, rfl⟩
      exact short_near_direction hK hp hf' ha hd2 hloc
    filter_upwards [hu] with x hx
    intro hv
    by_cases hxp : x = p
    · exact hxp ▸ hp
    have hpos : 0 < ‖x - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxp)
    have hn := radial_smul hv (inv_pos.mpr hpos)
    have hunit : ‖x - p‖⁻¹ • (x - p) ∈ sphere (0 : E) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul_of_nonneg (inv_pos.mpr hpos).le,
        inv_mul_cancel₀ hpos.ne']
    have hmem := hx _ ⟨hunit, hn⟩ hn
    rwa [smul_inv_smul₀ hpos.ne', add_sub_cancel] at hmem

/-- A compact convex set whose radial cones are closed has only finitely
many extreme points: near every p every other point can be extended from p. -/
theorem finite_extreme_of_radial_closed (hc : IsCompact K) (hK : Convex ℝ K)
    (hr : ∀ x ∈ K, IsClosed (radial K x)) : (K.extremePoints ℝ).Finite := by
  by_contra hinf
  obtain ⟨p, hp, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hc extremePoints_subset
  have hloc := localCone_all _ (L := ⊤) rfl (fun _ _ _ _ ↦ Submodule.mem_top) hK hr hp
  have ht : Tendsto (fun x ↦ p + (2 : ℝ) • (x - p)) (𝓝 p) (𝓝 p) := by
    simpa using (show Continuous (fun x ↦ p + (2 : ℝ) • (x - p)) by fun_prop).tendsto p
  obtain ⟨x, ⟨hne, hx⟩, h⟩ :=
    ((accPt_iff_frequently.mp hacc).and_eventually (ht.eventually hloc)).exists
  have hrad : x - p ∈ radial K p :=
    ⟨1, one_pos, by simpa only [one_smul, add_sub_cancel] using extremePoints_subset hx⟩
  have hext : p + (2 : ℝ) • (x - p) ∈ K := h (by
    rw [add_sub_cancel_left]
    exact radial_smul hrad (by norm_num))
  apply hne
  symm
  apply (mem_extremePoints_iff_left.mp hx).2 p hp _ hext
  rw [openSegment_eq_image']
  exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by module⟩

/-- Shapiro–Nemirovski Lemma 1, the direction used in §2. -/
theorem polytope_of_radial_closed (hc : IsCompact K) (hK : Convex ℝ K)
    (hr : ∀ x ∈ K, IsClosed (radial K x)) :
    ∃ V : Set E, V.Finite ∧ convexHull ℝ V = K := by
  have hfin := finite_extreme_of_radial_closed hc hK hr
  refine ⟨_, hfin, ?_⟩
  rw [← (hfin.isClosed_convexHull ℝ).closure_eq]
  exact closure_convexHull_extremePoints hc hK

/-- R403 §§1–2: the stated stationary hypotheses imply polytopality.
The basis-to-stationary construction and the symmetry argument are not assumed
to be formalized. No radial cone characterization is supplied as a premise. -/
theorem polytope_of_stationary [MeasurableSpace E] [BorelSpace E]
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {P : Set E → H →L[ℂ] H} {M : E → H →L[ℂ] H} {γ : ℝ}
    (μ : MeasureTheory.Measure E) [μ.IsAddHaarMeasure]
    (hK : Convex ℝ K) (hc : IsCompact K) (ho : (interior K).Nonempty)
    (hP : Spectral P) (hatom : ∃ v, v ≠ 0 ∧ P {0} v = v)
    (hM : Continuous M) (hid : ∀ z x, M z (M z x) = M z x)
    (hγ : 0 ≤ γ) (hlt : γ < 1)
    (hcmp : ∀ᵐ z ∂μ, ‖P (cutoff K z) - M z‖ ≤ γ) :
    ∃ V : Set E, V.Finite ∧ convexHull ℝ V = K :=
  polytope_of_radial_closed hc hK
    (fun _ hx ↦ radial_closed_of_stationary μ hK hc.isClosed ho hP hatom hM hid hγ hlt hcmp hx)

#print axioms finite_extreme_of_radial_closed
#print axioms polytope_of_radial_closed
#print axioms polytope_of_stationary

end KiwiLean.R403
