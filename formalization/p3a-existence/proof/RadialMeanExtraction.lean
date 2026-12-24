import RadialPolynomialSlope
namespace KiwiLean.P3a
open Filter MeasureTheory
open scoped Topology BigOperators Interval

theorem intervalCesaro_sum {J : Type*} (s : Finset J) (f : J→ℝ→ℝ)
    (hf : ∀ i∈s, Continuous (f i)) (n : ℕ) :
    intervalCesaro (fun t => ∑ i ∈ s, f i t) n = ∑ i ∈ s, intervalCesaro (f i) n := by
  unfold intervalCesaro
  rw [intervalIntegral.integral_finsetSum (fun i hi => (hf i hi).intervalIntegrable _ _),Finset.mul_sum]

theorem intervalCesaro_ultra_limit (f : ℝ→ℝ) (M : ℝ) (hM : 0≤M)
    (hf : ∀ t, ‖f t‖≤M) (l : Ultrafilter ℕ) :
    ∃ a : ℝ, ‖a‖≤M ∧ Tendsto (intervalCesaro f) (l : Filter ℕ) (𝓝 a) := by
  let L : Ultrafilter ℝ := l.map (intervalCesaro f)
  have he : Set.Icc (-M) M ∈ L := by
    change {n | intervalCesaro f n ∈ Set.Icc (-M) M} ∈ (l : Filter ℕ)
    apply Eventually.of_forall
    intro n
    exact abs_le.mp (intervalCesaro_bound f M hM hf n)
  obtain ⟨a,ha,hla⟩ := isCompact_Icc.ultrafilter_le_nhds' L he
  exact ⟨a,abs_le.mpr ha,hla⟩

theorem intervalCesaro_eventual_lower (f : ℝ→ℝ) (hfc : Continuous f) (c : ℝ)
    (h : ∀ ε>0, ∀ᶠ t in atTop, c-ε≤f t)
    (l : Filter ℕ) [NeBot l] (hl : l≤atTop)
    {a : ℝ} (hlim : Tendsto (intervalCesaro f) l (𝓝 a)) : c≤a := by
  let g (t : ℝ) := max (c-f t) 0
  have hgc : Continuous g := (continuous_const.sub hfc).max continuous_const
  have hgl : Tendsto g atTop (𝓝 0) := by
    apply tendsto_order.2
    constructor
    · intro s hs
      exact Eventually.of_forall fun x => hs.trans_le (le_max_right _ _)
    · intro s hs
      filter_upwards [h (s/2) (by positivity)] with t ht
      exact max_lt (by linarith) hs
  have hmean := (intervalCesaro_tendsto_of_tendsto g hgc _ hgl).mono_left hl
  have hsum : Tendsto (fun n => intervalCesaro f n + intervalCesaro g n) l (𝓝 a) := by
    simpa only [add_zero] using hlim.add hmean
  have he : ∀ᶠ n in l, c ≤ intervalCesaro f n + intervalCesaro g n := by
    filter_upwards [(eventually_ge_atTop (1:ℕ)).filter_mono hl] with n hn
    have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    have hh : ∀ t, c ≤ f t + g t := fun t => by dsimp [g]; linarith [le_max_left (c-f t) 0]
    have hI := intervalIntegral.integral_mono (μ:=volume) (a:=0) (b:=(n:ℝ))
      hn0.le (continuous_const.intervalIntegrable _ _)
      ((hfc.add hgc).intervalIntegrable _ _) hh
    change (∫ x in (0:ℝ)..(n:ℝ), c) ≤ ∫ x in (0:ℝ)..(n:ℝ), f x+g x at hI
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      intervalIntegral.integral_add (hfc.intervalIntegrable _ _) (hgc.intervalIntegrable _ _)] at hI
    rw [intervalCesaro,intervalCesaro,←mul_add]
    have H := mul_le_mul_of_nonneg_left hI (inv_nonneg.mpr hn0.le)
    rwa [← mul_assoc,inv_mul_cancel₀ hn0.ne',one_mul] at H
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hsum he

/-- Bounded time profiles satisfying asymptotic shifted equations have a
simultaneous limiting profile solving the unshifted equations. -/
theorem exists_radial_mean_profile {I J : Type*} [Fintype J] (f : I→ℝ→ℝ)
    (hfc : ∀ i, Continuous (f i)) (M : ℝ) (hM : 0≤M) (hfb : ∀ i t, ‖f i t‖≤M)
    (b : J→ℝ) (next : I→J→I) (r : I→ℝ)
    (hEq : ∀ i, Tendsto (fun t => ∑ j,f (next i j) (t-b j)) atTop (𝓝 (r i)))
    (lo : I→ℝ) (hlo : ∀ i ε, 0<ε → ∀ᶠ t in atTop, lo i - ε ≤ f i t)
    (i₀ : I) (anchor : ℝ) (ha : Tendsto (f i₀) atTop (𝓝 anchor)) :
    ∃ g : I→ℝ, (∀ i, ‖g i‖≤M ∧ lo i≤g i) ∧ (∀ i, (∑ j, g (next i j))=r i) ∧
      g i₀=anchor := by
  classical
  let l := Ultrafilter.of (atTop : Filter ℕ)
  have hl : (l : Filter ℕ)≤atTop := Ultrafilter.of_le _
  choose g hM' hg using fun i => intervalCesaro_ultra_limit (f i) M hM (hfb i) l
  refine ⟨g,fun i => ⟨hM' i,intervalCesaro_eventual_lower (f i) (hfc i) _ (hlo i) l hl (hg i)⟩,?_,?_⟩
  · intro i
    have hc (j : J) : Continuous (fun t => f (next i j) (t-b j)) :=
      (hfc _).comp (continuous_id.sub continuous_const)
    have H := (intervalCesaro_tendsto_of_tendsto _ (continuous_finsetSum _ fun j _ => hc j)
      _ (hEq i)).mono_left hl
    have hh (n : ℕ) : intervalCesaro (fun t => ∑ j, f (next i j) (t-b j)) n =
        ∑ j, intervalCesaro (fun t => f (next i j) (t-b j)) n :=
      intervalCesaro_sum _ _ (fun j _ => hc j) n
    rw [funext hh] at H
    have Hterm (j : J) : Tendsto (intervalCesaro (fun t => f (next i j) (t-b j)))
        (l : Filter ℕ) (𝓝 (g (next i j))) := by
      have hh := (intervalCesaro_tendsto_shift_zero (f (next i j)) (hfc _) M (b j) (hfb _)).mono_left hl
      have eq (n : ℕ) : intervalCesaro (fun t => f (next i j) (t-b j)) n =
          (intervalCesaro (fun t => f (next i j) (t-b j)) n - intervalCesaro (f (next i j)) n) +
            intervalCesaro (f (next i j)) n := by ring
      rw [funext eq]
      simpa only [zero_add] using hh.add (hg (next i j))
    exact tendsto_nhds_unique (tendsto_finsetSum _ (fun j _ => Hterm j)) H
  · exact tendsto_nhds_unique (hg i₀)
      ((intervalCesaro_tendsto_of_tendsto (f i₀) (hfc i₀) anchor ha).mono_left hl)

#print axioms exists_radial_mean_profile
end KiwiLean.P3a
