import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

/-!
# R403: stationary comparison and the two boundary limits

This is a partial formalization of §§1–2 of the R403 manuscript. We assume the
spectral cutoff data and a.e. stationary norm comparison, *not* an exponential
basis. The construction of those data from a basis is not included here.

We use predicates for the zero-one symbols: each one-sided limit is witnessed
by eventual constancy. A countable grid tending to zero in both variables
suffices for the operator estimates, so no endpoints of rays need to be good.
-/

open Filter Set MeasureTheory Topology
noncomputable section
namespace KiwiLean.R403

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {K : Set E} {p q e n : E}

/-- The radial cone of feasible directions, without taking a closure. -/
def radial (K : Set E) (p : E) : Set E := {v | ∃ t : ℝ, 0 < t ∧ p + t • v ∈ K}

/-- The frequencies selected at parameter `z`. -/
def cutoff (K : Set E) (z : E) : Set E := {θ | z + θ ∈ interior K}

/-- Frequencies in the manuscript's symbol `J`. -/
def ray (K : Set E) (p e n : E) (t r : ℝ) : Set E :=
  cutoff K (p + t • (e + r • n))

/-- Limit of a family of sets from the right at zero. This uses eventual
membership; the lemmas below establish eventual *nonmembership* off this set. -/
def right (S : ℝ → Set E) : Set E := {θ | ∀ᶠ u in 𝓝[>] (0 : ℝ), θ ∈ S u}

/-- Slope first, then time. -/
def A (K : Set E) (p e n : E) := right (fun t ↦ right (ray K p e n t))

/-- Time first, then slope. -/
def D (K : Set E) (p e n : E) := right (fun r ↦ right (fun t ↦ ray K p e n t r))

lemma mem_ray_iff (θ : E) (t r : ℝ) :
    θ ∈ ray K p e n t r ↔ p + θ + t • (e + r • n) ∈ interior K := by
  change p + t • (e + r • n) + θ ∈ interior K ↔ _
  rw [add_right_comm]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Every convex slice of the real line has a definite one-sided trace. -/
lemma right_stable {S : ℝ → Set E} {θ : E} (h : Convex ℝ {u | θ ∈ S u}) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ), θ ∈ S u ↔ θ ∈ right S := by
  by_cases hθ : θ ∈ right S
  · exact (show ∀ᶠ u in 𝓝[>] (0 : ℝ), θ ∈ S u from hθ).mono
      fun _ hu ↦ iff_of_true hu hθ
  · have hn : ∀ᶠ u in 𝓝[>] (0 : ℝ), θ ∉ S u := by
      by_contra hf
      change ∃ᶠ u in 𝓝[>] (0 : ℝ), θ ∈ S u at hf
      have hz : (0 : ℝ) ∈ closure {u | θ ∈ S u} :=
        (hf.filter_mono nhdsWithin_le_nhds).mem_closure
      obtain ⟨b, hb, hb'⟩ := (hf.and_eventually eventually_mem_nhdsWithin).exists
      exact hθ (mem_nhdsGT_iff_exists_Ioo_subset.mpr
        ⟨b, hb', h.Ioo_subset_of_mem_closure hz (subset_closure hb)⟩)
    exact hn.mono fun _ hu ↦ iff_of_false hu hθ

lemma convex_time (hK : Convex ℝ K) (θ : E) (r : ℝ) :
    Convex ℝ {t | θ ∈ ray K p e n t r} := by
  simp only [mem_ray_iff]
  intro s hs t ht a b ha hb hab
  have heq : p + θ + (a • s + b • t) • (e + r • n) =
      a • (p + θ + s • (e + r • n)) + b • (p + θ + t • (e + r • n)) := by
    rw [show b = 1 - a by linarith]
    simp only [smul_eq_mul]
    module
  change p + θ + (a • s + b • t) • (e + r • n) ∈ interior K
  rw [heq]
  exact hK.interior hs ht ha hb hab

lemma convex_slope (hK : Convex ℝ K) (θ : E) (t : ℝ) :
    Convex ℝ {r | θ ∈ ray K p e n t r} := by
  simp only [mem_ray_iff]
  intro r hr s hs a b ha hb hab
  have heq : p + θ + t • (e + (a • r + b • s) • n) =
      a • (p + θ + t • (e + r • n)) + b • (p + θ + t • (e + s • n)) := by
    rw [show b = 1 - a by linarith]
    simp only [smul_eq_mul]
    module
  change p + θ + t • (e + (a • r + b • s) • n) ∈ interior K
  rw [heq]
  exact hK.interior hr hs ha hb hab

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- At the outer step use the same sufficiently small inner parameter at
both endpoints. No compactness or uniformity over the frequencies is needed. -/
lemma convex_right {S : ℝ → ℝ → Set E} {θ : E}
    (h : ∀ y, Convex ℝ {x | θ ∈ S x y}) :
    Convex ℝ {x | θ ∈ right (S x)} := by
  intro x hx z hz a b ha hb hab
  change ∀ᶠ y in 𝓝[>] (0 : ℝ), θ ∈ S x y at hx
  change ∀ᶠ y in 𝓝[>] (0 : ℝ), θ ∈ S z y at hz
  exact (hx.and hz).mono fun y hy ↦ h y hy.1 hy.2 ha hb hab

theorem two_orders_stabilize (hK : Convex ℝ K) (θ : E) :
    (∀ t, ∀ᶠ r in 𝓝[>] (0 : ℝ), θ ∈ ray K p e n t r ↔ θ ∈ right (ray K p e n t)) ∧
    (∀ᶠ t in 𝓝[>] (0 : ℝ), θ ∈ right (ray K p e n t) ↔ θ ∈ A K p e n) ∧
    (∀ r, ∀ᶠ t in 𝓝[>] (0 : ℝ), θ ∈ ray K p e n t r ↔ θ ∈ right (fun t ↦ ray K p e n t r)) ∧
    (∀ᶠ r in 𝓝[>] (0 : ℝ), θ ∈ right (fun t ↦ ray K p e n t r) ↔ θ ∈ D K p e n) :=
  ⟨fun t ↦ right_stable (convex_slope hK θ t),
    right_stable (convex_right (convex_time hK θ)),
    fun r ↦ right_stable (convex_time hK θ r),
    right_stable (convex_right (convex_slope hK θ))⟩

private lemma ray_to_base (hc : IsClosed K) {t : ℝ}
    (h : ∀ᶠ r in 𝓝[>] (0 : ℝ), q + t • (e + r • n) ∈ interior K) : q + t • e ∈ K := by
  have ht : Tendsto (fun r : ℝ ↦ q + t • (e + r • n)) (𝓝[>] 0) (𝓝 (q + t • e)) := by
    simpa using (show Continuous (fun r : ℝ ↦ q + t • (e + r • n)) by fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0) |>.tendsto
  exact hc.mem_of_tendsto ht (h.mono fun _ hr ↦ interior_subset hr)

private lemma enter_short (hK : Convex ℝ K) (hq : q ∈ K) {v : E} {t : ℝ} (ht : 0 < t)
    (hy : q + t • v ∈ interior K) : ∀ᶠ s in 𝓝[>] (0 : ℝ), q + s • v ∈ interior K := by
  filter_upwards [Ioc_mem_nhdsGT ht] with s hs
  have h := hK.add_smul_mem_interior hq hy
    (show s / t ∈ Ioc (0 : ℝ) 1 from ⟨div_pos hs.1 ht, (div_le_one ht).mpr hs.2⟩)
  rwa [smul_smul, div_mul_cancel₀ _ ht.ne'] at h

/-- The nontrivial order relation, without interchanging the limits. -/
theorem A_subset_D (hK : Convex ℝ K) (hc : IsClosed K) : A K p e n ⊆ D K p e n := by
  intro θ hθ
  change ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᶠ r in 𝓝[>] (0 : ℝ), θ ∈ ray K p e n t r at hθ
  simp only [mem_ray_iff] at hθ
  have hq : p + θ ∈ K := by
    have ht : Tendsto (fun t : ℝ ↦ p + θ + t • e) (𝓝[>] 0) (𝓝 (p + θ)) := by
      simpa using (show Continuous (fun t : ℝ ↦ p + θ + t • e) by fun_prop).continuousWithinAt
        (x := 0) (s := Ioi 0) |>.tendsto
    exact hc.mem_of_tendsto ht (hθ.mono fun _ hr ↦ ray_to_base hc hr)
  obtain ⟨t, hrt, ht⟩ := (hθ.and eventually_mem_nhdsWithin).exists
  change ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ s in 𝓝[>] (0 : ℝ), θ ∈ ray K p e n s r
  simp only [mem_ray_iff]
  exact hrt.mono fun _ hy ↦ enter_short hK hq ht hy

theorem zero_notMem_A (hc : IsClosed K) (he : e ∉ radial K p) : 0 ∉ A K p e n := by
  intro h
  change ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 ∈ ray K p e n t r at h
  simp only [mem_ray_iff, add_zero] at h
  obtain ⟨t, hr, ht⟩ := (h.and eventually_mem_nhdsWithin).exists
  exact he ⟨t, ht, ray_to_base hc hr⟩

/-- Approximate `e` by a feasible `v`, putting the small error into the
interior endpoint. The convex combination reaches exactly the perturbed ray. -/
theorem perturbed_ray (hK : Convex ℝ K) (he : e ∈ closure (radial K p))
    (hn : p + n ∈ interior K) {r : ℝ} (hr : 0 < r) :
    ∃ t : ℝ, 0 < t ∧ p + t • (e + r • n) ∈ interior K := by
  have h : ∀ᶠ v in 𝓝 e, p + n + r⁻¹ • (e - v) ∈ interior K := by
    have hf : Continuous (fun v ↦ p + n + r⁻¹ • (e - v)) := by fun_prop
    exact hf.continuousAt (x := e) (isOpen_interior.mem_nhds (by simpa using hn))
  obtain ⟨v, ⟨s, hs, hv⟩, hw⟩ := ((mem_closure_iff_frequently.mp he).and_eventually h).exists
  let c := (1 + s * r)⁻¹
  have hc : 0 < c := by unfold c; positivity
  have hsum : c + c * s * r = 1 := by
    rw [mul_assoc, ← mul_one_add]
    exact inv_mul_cancel₀ (by positivity)
  refine ⟨c * s, mul_pos hc hs, ?_⟩
  have hmem := hK.combo_self_interior_mem_interior hv hw hc.le (mul_pos (mul_pos hc hs) hr) hsum
  convert hmem using 1
  rw [smul_add (c * s * r), smul_smul (c * s * r), mul_inv_cancel_right₀ hr.ne']
  suffices p + (c * s) • (e + r • n) =
      (c + c * s * r) • p + (c * s) • (e + r • n) by
    rw [this]; module
  rw [hsum, one_smul]

theorem zero_mem_D (hK : Convex ℝ K) (hp : p ∈ K) (he : e ∈ closure (radial K p))
    (hn : p + n ∈ interior K) : 0 ∈ D K p e n := by
  change ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ∈ ray K p e n t r
  simp only [mem_ray_iff, add_zero]
  filter_upwards [eventually_mem_nhdsWithin] with r hr
  obtain ⟨t, ht, hy⟩ := perturbed_ray hK he hn hr
  exact enter_short hK hp ht hy

#print axioms two_orders_stabilize
#print axioms A_subset_D
#print axioms zero_notMem_A
#print axioms zero_mem_D

end KiwiLean.R403

namespace KiwiLean.R403

variable {E : Type*} [MeasurableSpace E]
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- §1, in fact for idempotents in a Banach space. Invertibility of
`I - M + P` lifts `M x` to the smaller range. Invertibility of
`I - Q + M` forces the lift to agree with `x` on the larger range. -/
theorem nested_fixed [CompleteSpace H] {P Q M : H →L[ℂ] H}
    (hP : ∀ x, P (P x) = P x) (hQP : ∀ x, Q (P x) = P x)
    (hM : ∀ x, M (M x) = M x)
    (hPM : ‖P - M‖ < 1) (hQM : ‖Q - M‖ < 1) {x : H} (hx : Q x = x) :
    P x = x := by
  rw [norm_sub_rev] at hPM
  obtain ⟨B, hB⟩ := (isUnit_one_sub_of_norm_lt_one hPM).exists_right_inv
  obtain ⟨C, hC⟩ := (isUnit_one_sub_of_norm_lt_one hQM).exists_left_inv
  have h₁ := DFunLike.congr_fun hB x
  simp only [mul_apply_eq_comp, sub_apply,
    one_apply_eq_self] at h₁
  have h₂ : M (P (B x)) = M x := by
    simpa only [map_sub, hM, sub_sub_cancel] using congrArg M h₁
  have h₃ : (1 - (Q - M)) (x - P (B x)) = 0 := by
    simp only [sub_apply, one_apply_eq_self, map_sub,
      hx, hQP, h₂, sub_sub_cancel, sub_self]
  have h₄ : x = P (B x) := by
    apply sub_eq_zero.mp
    have := DFunLike.congr_fun hC (x - P (B x))
    rw [mul_apply_eq_comp, one_apply_eq_self, h₃, map_zero] at this
    exact this.symm
  exact (congrArg P h₄).trans ((hP _).trans h₄.symm)

/-- Only the following PVM properties are needed for §2. The finite scalar
measures are genuine measures; no limit, ray, or continuity assertion is a field. -/
structure Spectral (P : Set E → H →L[ℂ] H) : Prop where
  inter : ∀ {s t : Set E}, MeasurableSet s → MeasurableSet t → ∀ x, P s (P t x) = P (s ∩ t) x
  union : ∀ {s t : Set E}, MeasurableSet s → MeasurableSet t → Disjoint s t →
    ∀ x, P (s ∪ t) x = P s x + P t x
  scalar : ∀ x, ∃ μ : Measure E, IsFiniteMeasure μ ∧
    ∀ s, MeasurableSet s → (μ s).toReal = ‖P s x‖ ^ 2

variable {P : Set E → H →L[ℂ] H}

lemma Spectral.split (hp : Spectral P) {s b : Set E} (hs : MeasurableSet s) (hb : MeasurableSet b)
    (x : H) : P s x = P (s \ b) x + P (s ∩ b) x := by
  simpa only [sdiff_union_inter] using hp.union (hs.diff hb) (hs.inter hb) disjoint_sdiff_inter x

/-- Strong convergence of the projections from pointwise eventual agreement.
The tail union of all disagreement sets decreases to the empty set. -/
theorem Spectral.strong_limit (hp : Spectral P) {S : ℕ → Set E} {T : Set E}
    (hs : ∀ i, MeasurableSet (S i)) (ht : MeasurableSet T)
    (h : ∀ θ, ∀ᶠ i in atTop, θ ∈ S i ↔ θ ∈ T) (x : H) :
    Tendsto (fun i ↦ P (S i) x) atTop (𝓝 (P T x)) := by
  obtain ⟨μ, hμ, hnorm⟩ := hp.scalar x
  let b (i : ℕ) := ⋃ j ≥ i, ((S j \ T) ∪ (T \ S j))
  have hb (i : ℕ) : MeasurableSet (b i) :=
    MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦
      ((hs j).diff ht).union (ht.diff (hs j))
  have hmono : Antitone b := by
    intro i j hij θ hθ
    obtain ⟨k, hk, hk'⟩ := mem_iUnion₂.mp hθ
    exact mem_iUnion₂.mpr ⟨k, hij.trans hk, hk'⟩
  have hempty : ⋂ i, b i = ∅ := by
    apply eq_empty_of_forall_notMem
    intro θ hθ
    obtain ⟨i, hi⟩ := eventually_atTop.1 (h θ)
    obtain ⟨j, hj, hj'⟩ := mem_iUnion₂.mp (mem_iInter.mp hθ i)
    rcases hj' with ⟨ha, ha'⟩ | ⟨ha, ha'⟩
    · exact ha' ((hi j hj).mp ha)
    · exact ha' ((hi j hj).mpr ha)
  have hzero : Tendsto (fun i ↦ Real.sqrt (μ (b i)).toReal) atTop (𝓝 0) := by
    have hlim := tendsto_measure_iInter_atTop (μ := μ)
      (fun i ↦ (hb i).nullMeasurableSet) hmono ⟨0, measure_ne_top μ _⟩
    rw [hempty, measure_empty] at hlim
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto _).comp
      ((ENNReal.tendsto_toReal (by simp : (0 : ENNReal) ≠ ⊤)).comp hlim)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using hzero.add hzero :
      Tendsto (fun i ↦ Real.sqrt (μ (b i)).toReal + Real.sqrt (μ (b i)).toReal) atTop (𝓝 0))
    (fun _ ↦ norm_nonneg _) ?_
  intro i
  have hsmall (s : Set E) (hsm : MeasurableSet s) :
      ‖P (s ∩ b i) x‖ ≤ Real.sqrt (μ (b i)).toReal := by
    have hle := Real.sqrt_le_sqrt (ENNReal.toReal_mono (measure_ne_top μ (b i))
      (measure_mono (inter_subset_right (s := s))))
    rwa [hnorm _ (hsm.inter (hb i)), Real.sqrt_sq (norm_nonneg _)] at hle
  have heq : S i \ b i = T \ b i := by
    ext θ
    constructor
    · rintro ⟨ha, hn⟩
      exact ⟨by
        by_contra ht'
        exact hn (mem_iUnion₂.mpr ⟨i, le_rfl, Or.inl ⟨ha, ht'⟩⟩), hn⟩
    · rintro ⟨ha, hn⟩
      exact ⟨by
        by_contra hs'
        exact hn (mem_iUnion₂.mpr ⟨i, le_rfl, Or.inr ⟨ha, hs'⟩⟩), hn⟩
  change ‖P (S i) x - P T x‖ ≤ _
  rw [hp.split (hs i) (hb i), hp.split ht (hb i), heq, add_sub_add_left_eq_sub]
  exact (norm_sub_le _ _).trans (add_le_add (hsmall _ (hs i)) (hsmall _ ht))

#print axioms nested_fixed
#print axioms Spectral.strong_limit
end KiwiLean.R403

namespace KiwiLean.R403

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
variable {P : Set E → H →L[ℂ] H} {M : E → H →L[ℂ] H} {γ : ℝ} {K : Set E} {p e n : E}

omit [NormedSpace ℝ E] [BorelSpace E] in
/-- Pass the uniform estimate to a one-sided limit. We only require the bound
at the countably many parameters on a chosen approaching sequence. -/
lemma Spectral.right_bound (hp : Spectral P) (hM : Continuous M) (hγ : 0 ≤ γ)
    {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝[>] 0))
    {S : ℝ → Set E} {z : ℝ → E} {w : E}
    (hz : Continuous z) (hw : z 0 = w)
    (hstable : ∀ θ, ∀ᶠ t in 𝓝[>] (0 : ℝ), θ ∈ S t ↔ θ ∈ right S)
    (h : ∀ i, MeasurableSet (S (u i)) ∧ ‖P (S (u i)) - M (z (u i))‖ ≤ γ) :
    MeasurableSet (right S) ∧ ‖P (right S) - M w‖ ≤ γ := by
  have heq : ∀ θ, ∀ᶠ i in atTop, θ ∈ S (u i) ↔ θ ∈ right S :=
    fun θ ↦ hu.eventually (hstable θ)
  have hmeas : MeasurableSet (right S) := by
    have hr : right S = liminf (fun i ↦ S (u i)) atTop := by
      ext θ
      rw [mem_liminf_iff_eventually_mem]
      exact ⟨fun hθ ↦ (heq θ).mono fun _ he ↦ he.mpr hθ, fun hθ ↦
        let ⟨_, hi, hi'⟩ := (hθ.and (heq θ)).exists
        hi'.mp hi⟩
    rw [hr]
    exact .measurableSet_liminf fun i ↦ (h i).1
  refine ⟨hmeas, ContinuousLinearMap.opNorm_le_bound _ hγ fun x ↦ ?_⟩
  have hP := hp.strong_limit (fun i ↦ (h i).1) hmeas heq x
  have hMx : Continuous (fun t ↦ M (z t) x) := by fun_prop
  have hlim : Tendsto (fun i ↦ M (z (u i)) x) atTop (𝓝 (M w x)) := by
    rw [← hw]
    exact (hMx.tendsto 0).comp (hu.mono_right nhdsWithin_le_nhds)
  exact le_of_tendsto (hP.sub hlim).norm
    (Eventually.of_forall fun i ↦ (P (S (u i)) - M (z (u i))).le_of_opNorm_le (h i).2 x)

/-- A single inward direction makes *every* grid pair good. For each fixed
pair, pull the conull condition back by two translations and nonzero dilations. -/
lemma good_direction [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (p e : E) (ho : (interior K).Nonempty) {u : ℕ → ℝ} (hu : ∀ i, 0 < u i)
    {G : E → Prop} (hg : ∀ᵐ z ∂μ, G z) :
    ∃ n, p + n ∈ interior K ∧ ∀ i j, G (p + u i • (e + u j • n)) := by
  have ha : ∀ᵐ n ∂μ, ∀ i j, G (p + u i • (e + u j • n)) := by
    refine ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ?_
    have ht (x : E) := (measurePreserving_add_left μ x).quasiMeasurePreserving
    have hs (i : ℕ) := Measure.quasiMeasurePreserving_smul μ (hu i).ne'
    exact (hs j).ae ((ht e).ae ((hs i).ae ((ht p).ae hg)))
  have hU : IsOpen {n | p + n ∈ interior K} :=
    isOpen_interior.preimage (show Continuous (fun n ↦ p + n) by fun_prop)
  have hne : {n | p + n ∈ interior K}.Nonempty := by
    obtain ⟨x, hx⟩ := ho
    exact ⟨x - p, by simpa [add_sub_cancel] using hx⟩
  exact Measure.exists_mem_of_measure_ne_zero_of_ae (hU.measure_pos μ hne).ne'
    (ae_restrict_of_ae ha)

/-- Estimates in both orders at the *same* limiting parameter. -/
theorem Spectral.two_bounds (hp : Spectral P) (hK : Convex ℝ K)
    (hM : Continuous M) (hγ : 0 ≤ γ) {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝[>] 0))
    (h : ∀ i j, ‖P (ray K p e n (u i) (u j)) - M (p + u i • (e + u j • n))‖ ≤ γ) :
    (MeasurableSet (A K p e n) ∧ ‖P (A K p e n) - M p‖ ≤ γ) ∧
    (MeasurableSet (D K p e n) ∧ ‖P (D K p e n) - M p‖ ≤ γ) := by
  have hmeas (t r : ℝ) : MeasurableSet (ray K p e n t r) :=
    (isOpen_interior.preimage
      (show Continuous (fun θ ↦ p + t • (e + r • n) + θ) by fun_prop)).measurableSet
  have hs (θ : E) := two_orders_stabilize (p := p) (e := e) (n := n) hK θ
  constructor
  · refine hp.right_bound hM hγ hu (z := fun t ↦ p + t • e) (by fun_prop) (by simp)
      (fun θ ↦ (hs θ).2.1) fun i ↦ ?_
    exact hp.right_bound hM hγ hu (z := fun r ↦ p + u i • (e + r • n)) (by fun_prop)
      (by simp) (fun θ ↦ (hs θ).1 (u i)) fun j ↦ ⟨hmeas _ _, h i j⟩
  · refine hp.right_bound hM hγ hu (z := fun _ ↦ p) continuous_const rfl
      (fun θ ↦ (hs θ).2.2.2) fun j ↦ ?_
    exact hp.right_bound hM hγ hu (z := fun t ↦ p + t • (e + u j • n)) (by fun_prop)
      (by simp) (fun θ ↦ (hs θ).2.2.1 (u j)) fun i ↦ ⟨hmeas _ _, h i j⟩

/-- §2. Spectral comparison forces the radial cone at every point to be closed.
The atom hypothesis is the constant vector in the stationary representation.
The a.e. inequality is (2) in the manuscript. -/
theorem radial_closed_of_stationary [CompleteSpace H] [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (hK : Convex ℝ K) (hc : IsClosed K) (ho : (interior K).Nonempty)
    (hP : Spectral P) (hatom : ∃ v, v ≠ 0 ∧ P {0} v = v)
    (hM : Continuous M) (hid : ∀ z x, M z (M z x) = M z x)
    (hγ : 0 ≤ γ) (hlt : γ < 1)
    (hcmp : ∀ᵐ z ∂μ, ‖P (cutoff K z) - M z‖ ≤ γ) (hp : p ∈ K) :
    IsClosed (radial K p) := by
  suffices closure (radial K p) ⊆ radial K p from
    (subset_antisymm this subset_closure) ▸ (isClosed_closure (s := radial K p))
  intro e he
  by_contra hn
  obtain ⟨u, -, hpos, hu⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  obtain ⟨n, hinterior, hgood⟩ := good_direction μ p e ho hpos hcmp
  have hu' : Tendsto u atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu, Eventually.of_forall hpos⟩
  obtain ⟨⟨ha, ha'⟩, ⟨hd, hd'⟩⟩ := hP.two_bounds (n := n) (e := e) (p := p) hK hM hγ hu' hgood
  have ha0 : 0 ∉ A K p e n := zero_notMem_A hc hn
  have hd0 : 0 ∈ D K p e n := zero_mem_D hK hp he hinterior
  have had : A K p e n ⊆ D K p e n := A_subset_D hK hc
  obtain ⟨v, hv, hv'⟩ := hatom
  have hD : P (D K p e n) v = v := by
    simpa only [hv', inter_eq_self_of_subset_right (singleton_subset_iff.mpr hd0)]
      using hP.inter hd (measurableSet_singleton (0 : E)) v
  have hA : P (A K p e n) v = v :=
    nested_fixed
      (fun x ↦ by rw [hP.inter ha ha, inter_self])
      (fun x ↦ by rw [hP.inter hd ha, inter_eq_self_of_subset_right had])
      (hid p) (ha'.trans_lt hlt) (hd'.trans_lt hlt) hD
  have hdis : Disjoint (A K p e n) {0} := disjoint_singleton_right.mpr ha0
  have hzero := hP.inter ha (measurableSet_singleton (0 : E)) v
  rw [hv', hA, disjoint_iff_inter_eq_empty.mp hdis] at hzero
  obtain ⟨ν, _, hν⟩ := hP.scalar v
  have hnorm := hν ∅ .empty
  rw [← hzero, measure_empty, ENNReal.toReal_zero] at hnorm
  exact hv (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm.symm))

#print axioms radial_closed_of_stationary

end KiwiLean.R403
