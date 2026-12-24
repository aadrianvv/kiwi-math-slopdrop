import KiwiLean.R403DirectedBoundary

/-! # The norm gaps at a second crossing

Use a generic tangential direction, fixed for the whole family. A small
second-order displacement can be chosen separately at each parameter
and for each side. Its sign alone determines the limiting border. Thus
the first-order limits have the same uniform gap even at a ridge, not
just at almost every point on a facet.
-/

set_option autoImplicit false

open Set Filter Topology MeasureTheory
open scoped Classical
noncomputable section
namespace KiwiLean.R403.Slab

variable {E T ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [Finite ι] (S : Slab E T ι)
    {K : Set E} {m : E}

theorem generic_motion [MeasurableSpace T] [BorelSpace T] [FiniteDimensional ℝ T]
    (ν : Measure T) [ν.IsAddHaarMeasure] {l : T →L[ℝ] ℝ} (hl : l ≠ 0) :
    ∃ v : T, 0 < l v ∧ S.RegularMotion (S.tangent v) := by
  have he : ∃ v, 0 < l v := by
    by_contra! h
    apply hl
    ext x
    have := h (-x)
    rw [map_neg] at this
    exact (h x).antisymm (neg_nonpos.mp this)
  have h : ∀ᵐ v ∂ν, ∀ i, S.wall i (S.tangent v) ≠ 0 := by
    refine ae_all_iff.mpr fun i => ?_
    let F := (S.wall i).comp S.tangent
    have hn : F.ker ≠ ⊤ := by
      obtain ⟨x,hx⟩ := S.transverse i
      exact fun he => hx (show x ∈ F.ker by rw [he]; exact Submodule.mem_top)
    rw [ae_iff]
    simp only [not_not]
    exact Measure.addHaar_submodule ν F.ker hn
  have ho : IsOpen {v | 0 < l v} := isOpen_lt continuous_const l.continuous
  obtain ⟨v,hv,hh⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (ho.measure_pos ν he).ne' (ae_restrict_of_ae h)
  exact ⟨v,hv,S.parallel v,hh⟩

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {P : Set E → H →L[ℂ] H} {M : E → H →L[ℂ] H} {γ : ℝ}

omit [Finite ι] in
private theorem choose_sign (μ : Measure E) [μ.IsAddHaarMeasure]
    (p m : E) {u : ℕ → ℝ} (hu : ∀ i, 0 < u i) {G : E → Prop} (hg : ∀ᵐ z ∂μ, G z)
    {b : ℝ} (hb : b = 0 ∨ b = S.width) :
    ∃ n, ((0 < S.height n ∧ b = 0) ∨ (S.height n < 0 ∧ b = S.width)) ∧
      ∀ i, G (p + u i • (m+u i • n)) := by
  have hh : ∀ᵐ n ∂μ, ∀ i, G (p + u i • (m+u i • n)) := by
    refine ae_all_iff.mpr fun i => ?_
    have ht (x : E) := (measurePreserving_add_left μ x).quasiMeasurePreserving
    have hs := Measure.quasiMeasurePreserving_smul μ (hu i).ne'
    exact hs.ae ((ht m).ae (hs.ae ((ht p).ae hg)))
  obtain ⟨d,hd⟩ := S.inward
  rcases hb with rfl | rfl
  · have ho : IsOpen {n | 0 < S.height n} := isOpen_lt continuous_const S.height.continuous
    obtain ⟨n,hn,hh'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (ho.measure_pos μ ⟨d,hd⟩).ne' (ae_restrict_of_ae hh)
    exact ⟨n,Or.inl ⟨hn,rfl⟩,hh'⟩
  · have ho : IsOpen {n | S.height n < 0} := isOpen_lt S.height.continuous continuous_const
    have hd' : S.height (-d) < 0 := by rwa [map_neg,neg_neg_iff_pos]
    obtain ⟨n,hn,hh'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (ho.measure_pos μ ⟨-d,hd'⟩).ne' (ae_restrict_of_ae hh)
    exact ⟨n,Or.inr ⟨hn,rfl⟩,hh'⟩

theorem second_gap (μ : Measure E) [μ.IsAddHaarMeasure]
    (hK : S.Describes K) (hm : S.RegularMotion m) (hP : Spectral P)
    (hM : Continuous M) (hγ : 0 ≤ γ)
    (hcmp : ∀ᵐ z ∂μ, ‖P (cutoff K z) - M z‖ ≤ γ)
    (s : E) {b : ℝ} (hb : b = 0 ∨ b = S.width) :
    ‖P (fibreCut s (S.middle m)) + P (fibreCut s (S.border m b)) - M (S.p+s)‖ ≤ γ := by
  obtain ⟨u, -, hpos, hu⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have hu' : Tendsto u atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu, Eventually.of_forall hpos⟩
  obtain ⟨n,hn,hg⟩ := S.choose_sign μ (S.p+s) m hpos hcmp hb
  let F := fun t : ℝ => ray K (S.p+s) m n t t
  have he : right F = fibreCut s (S.middle m ∪ S.border m b) := by
    ext θ
    have h := S.curved_stable hK hm hn s θ
    constructor
    · intro hθ
      obtain ⟨t,ht,ht'⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), θ ∈ F t from hθ).and h).exists
      exact ht'.mp ht
    · exact fun hθ => h.mono fun _ ht => ht.mpr hθ
  have hs : ∀ θ, ∀ᶠ t in 𝓝[>] (0:ℝ), θ ∈ F t ↔ θ ∈ right F := by
    rw [he]
    exact S.curved_stable hK hm hn s
  have hlim := hP.right_bound hM hγ hu' (z := fun t => S.p+s+t • (m+t • n))
    (w := S.p+s) (by fun_prop) (by simp) hs (fun i => ⟨measurable_cutoff K _,hg i⟩)
  have hd : Disjoint (fibreCut s (S.middle m)) (fibreCut s (S.border m b)) :=
    (S.disjoint_middle_border m hb).preimage (fun x => s+x)
  have hsum : P (fibreCut s (S.middle m ∪ S.border m b)) =
      P (fibreCut s (S.middle m)) + P (fibreCut s (S.border m b)) :=
    ContinuousLinearMap.ext (hP.union (measurable_fibreCut (S.measurable_middle m) s)
      (measurable_fibreCut (S.measurable_border m b) s) hd)
  rw [← hsum,← he]
  exact hlim.2

end KiwiLean.R403.Slab
