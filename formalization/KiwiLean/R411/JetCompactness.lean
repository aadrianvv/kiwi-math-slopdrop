import KiwiLean.R411.AlternantReduction
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-! # Compactness of finitely many jets on a fixed interval

Arzelà–Ascoli is used only for the Lipschitz top jet. Integrating a
subsequential limit with the limiting initial values supplies a global
smooth representative and uniform convergence on the interval.
-/
noncomputable section
namespace KiwiLean.R411.Collar
open Set Filter BoundedContinuousFunction MeasureTheory intervalIntegral
open scoped Topology BoundedContinuousFunction

variable {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {L σ B : ℝ} {m : ℕ}

def Converges (F : ℕ → ℝ → ℝ) (G : ℝ → ℝ) (L : ℝ) :=
  ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ i, ∀ x ∈ Icc 0 L, |F i x - G x| ≤ e i

theorem Converges.point (h : Converges F G L) {x : ℝ} (hx : x ∈ Icc 0 L) :
    Tendsto (fun i => F i x) atTop (𝓝 (G x)) := by
  obtain ⟨e,he,hu⟩ := h
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg) (fun i => by rw [Real.dist_eq]; exact hu i x hx) he

theorem Converges.subseq (h : Converges F G L) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Converges (fun i => F (φ i)) G L := by
  obtain ⟨e,he,hu⟩ := h
  exact ⟨e ∘ φ,he.comp hφ.tendsto_atTop,fun i => hu (φ i)⟩

private theorem top_compact (hL : 0 ≤ L) (hs : 0 < σ) (hf : ∀ i, Continuous (F i))
    (hB : ∀ i, |F i 0| ≤ B)
    (hl : ∀ i, ∀ x ∈ Icc 0 L, ∀ y ∈ Icc 0 L, |F i x - F i y| ≤ σ * |x-y|) :
    ∃ (G : ℝ → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ Continuous G ∧
      Converges (fun i => F (φ i)) G L := by
  let f (i : ℕ) : Icc (0:ℝ) L →ᵇ ℝ := mkOfCompact
    ⟨fun x => F i x.val,(hf i).comp continuous_subtype_val⟩
  have hb (g : Icc (0:ℝ) L →ᵇ ℝ) (x : Icc (0:ℝ) L) (hg : g ∈ range f) :
      g x ∈ Metric.closedBall (0:ℝ) (B+σ*L) := by
    obtain ⟨i,rfl⟩ := hg
    change dist (F i x) 0 ≤ B+σ*L
    rw [Real.dist_eq,sub_zero]
    have hh := hl i _ x.property 0 (left_mem_Icc.mpr hL)
    rw [sub_zero,abs_of_nonneg x.property.1] at hh
    have hu := abs_add_le (F i x - F i 0) (F i 0)
    rw [sub_add_cancel] at hu
    linarith [hB i,mul_le_mul_of_nonneg_left x.property.2 hs.le]
  have he : Equicontinuous (fun (g : range f) t => g.val t) := by
    apply UniformEquicontinuous.equicontinuous
    rw [Metric.uniformEquicontinuous_iff]
    intro ε hε
    refine ⟨ε/σ,by positivity,?_⟩
    intro x y hxy g
    obtain ⟨i,hi⟩ := g.property
    rw [←hi]
    change dist (F i x) (F i y) < ε
    change dist (x:ℝ) (y:ℝ) < ε/σ at hxy
    rw [Real.dist_eq,lt_div_iff₀ hs,mul_comm] at hxy
    rw [Real.dist_eq]
    exact (hl i _ x.property _ y.property).trans_lt hxy
  have hc := arzela_ascoli _ (isCompact_closedBall _ _) (range f) hb he
  obtain ⟨g,_,φ,hφ,hg⟩ := hc.tendsto_subseq (x := f) fun i => subset_closure (mem_range_self i)
  let u (x : ℝ) : Icc (0:ℝ) L := ⟨max 0 (min L x),le_max_left _ _,
    max_le hL (min_le_left _ _)⟩
  have hu : Continuous u := Continuous.subtype_mk
    (continuous_const.max (continuous_const.min continuous_id)) _
  refine ⟨fun x => g (u x),φ,hφ,g.continuous.comp hu,fun i => dist (f (φ i)) g,
    tendsto_iff_dist_tendsto_zero.mp hg,?_⟩
  intro i x hx
  have hh := dist_coe_le_dist (f := f (φ i)) (g := g) (u x)
  rw [Real.dist_eq] at hh
  change |F (φ i) (max 0 (min L x)) - g (u x)| ≤ _ at hh
  rwa [min_eq_right hx.2,max_eq_right hx.1] at hh

private theorem lift_limit (hL : 0 ≤ L) (hf : ∀ i, Differentiable ℝ (F i))
    (hg : Continuous G) (h : Converges (fun i => deriv (F i)) G L)
    {a : ℝ} (ha : Tendsto (fun i => F i 0) atTop (𝓝 a)) :
    Converges F (fun x => a + ∫ y in (0:ℝ)..x, G y) L := by
  obtain ⟨e,he,hu⟩ := h
  let g (x : ℝ) := a + ∫ y in (0:ℝ)..x, G y
  have hd (x : ℝ) : HasDerivAt g (G x) x :=
    (integral_hasDerivAt_right (hg.intervalIntegrable 0 x)
      hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt).const_add a
  refine ⟨fun i => |F i 0-a| + e i*L,?_,?_⟩
  · simpa using (ha.sub (tendsto_const_nhds (x := a))).abs.add (he.mul_const L)
  intro i x hx
  let u := F i - g
  have hh : |u x - u 0| ≤ e i * |x-0| := by
    have hp (t : ℝ) := ((hf i t).hasDerivAt.sub (hd t))
    have hb (t : ℝ) (ht : t ∈ Icc 0 L) : ‖deriv u t‖ ≤ e i := by
      have hd' : HasDerivAt u _ t := hp t
      rw [hd'.deriv,Real.norm_eq_abs]
      exact hu i _ ht
    simpa only [Real.norm_eq_abs] using
      (convex_Icc 0 L).norm_image_sub_le_of_norm_deriv_le
        (fun t _ => (hp t).differentiableAt) hb (left_mem_Icc.mpr hL) hx
  rw [sub_zero,abs_of_nonneg hx.1] at hh
  have he' := (abs_nonneg _).trans (hu i _ hx)
  have ht := abs_add_le (u x-u 0) (u 0)
  rw [sub_add_cancel,show u 0 = F i 0 - a by simp [u,g]] at ht
  change |u x| ≤ _
  rw [show u 0 = F i 0 - a by simp [u,g]] at hh
  linarith only [ht,hh,mul_le_mul_of_nonneg_left hx.2 he']

theorem jet_compact (hL : 0 ≤ L) (hs : 0 < σ) (hf : ∀ i, ContDiff ℝ m (F i))
    (hB : ∀ j ≤ m, ∃ a : ℝ, ∀ i, |iteratedDeriv j (F i) 0| ≤ a)
    (hl : ∀ i, ∀ x ∈ Icc 0 L, ∀ y ∈ Icc 0 L,
      |iteratedDeriv m (F i) x - iteratedDeriv m (F i) y| ≤ σ * |x-y|) :
    ∃ (G : ℝ → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ ContDiff ℝ m G ∧
      Converges (fun i => F (φ i)) G L ∧
      Converges (fun i => iteratedDeriv m (F (φ i))) (iteratedDeriv m G) L := by
  induction m generalizing F with
  | zero =>
    obtain ⟨a,ha⟩ := hB 0 le_rfl
    simp only [iteratedDeriv_zero] at ha hl
    obtain ⟨G,φ,hφ,hg,he⟩ := top_compact hL hs (fun i => (hf i).continuous) ha hl
    exact ⟨G,φ,hφ,by simpa using hg,he,by simpa⟩
  | succ m ih =>
    have hd := fun i => (smooth_succ.mp (hf i)).1
    have hf' := fun i => (smooth_succ.mp (hf i)).2
    have hb (j : ℕ) (hj : j ≤ m) : ∃ a, ∀ i, |iteratedDeriv j (deriv (F i)) 0| ≤ a := by
      simpa only [iteratedDeriv_succ'] using hB (j+1) (by omega)
    simp only [iteratedDeriv_succ'] at hl
    obtain ⟨H,φ,hφ,hh,he,ht⟩ := ih hf' hb hl
    obtain ⟨B,hb'⟩ := hB 0 (by omega)
    simp only [iteratedDeriv_zero] at hb'
    obtain ⟨a,_,ψ,hψ,ha⟩ := (isCompact_Icc (a := -B) (b := B)).tendsto_subseq
      (x := fun i => F (φ i) 0) fun i => abs_le.mp (hb' (φ i))
    let g (x : ℝ) := a + ∫ y in (0:ℝ)..x, H y
    have hg (x : ℝ) : HasDerivAt g (H x) x :=
      (integral_hasDerivAt_right (hh.continuous.intervalIntegrable 0 x)
        hh.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
        hh.continuous.continuousAt).const_add a
    have hg' : deriv g = H := funext fun x => (hg x).deriv
    refine ⟨g,φ ∘ ψ,hφ.comp hψ,?_,?_,?_⟩
    · rw [smooth_succ,hg']
      exact ⟨fun x => (hg x).differentiableAt,hh⟩
    · exact lift_limit hL (fun i => hd (φ (ψ i))) hh.continuous (he.subseq hψ) ha
    · simp only [iteratedDeriv_succ',hg']
      exact ht.subseq hψ

#print axioms jet_compact
end KiwiLean.R411.Collar
