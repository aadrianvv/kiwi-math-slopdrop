import KiwiLean.R404.TriangularWindowPaths
import KiwiLean.R404.MovingParameterLimits

/-! R404 §5: all moving near-critical parameter and positive volume
sequences share the same profile. This gives joint continuity and
uniform convergence on compact parameter-volume ranges. -/

noncomputable section

open Set Filter Function
open scoped ENNReal Topology ContDiff

namespace KiwiLean.R404

theorem uniformOn_compact_real_of_moving_parameter {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (F : ℝ → X → Y) (g : X → Y)
    (hseq : ∀ (r : ℕ → ℝ) (u : ℕ → X) (x : X), Tendsto r atTop atTop →
      Tendsto u atTop (𝓝 x) → Tendsto (fun n => F (r n) (u n)) atTop (𝓝 (g x)))
    {K : Set X} (hK : IsCompact K) : TendstoUniformlyOn F g atTop K := by
  have cg := continuous_of_moving_parameter (fun k : ℕ => F (k:ℝ)) g
    (fun k u x hk hu => hseq (fun i => (k i:ℝ)) u x (tendsto_natCast_atTop_atTop.comp hk) hu)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  by_contra hb
  have hbad (T : ℝ) : ∃ r ≥ T, ∃ x ∈ K, ε ≤ dist (g x) (F r x) := by
    by_contra! h
    exact hb (eventually_atTop.mpr ⟨T,h⟩)
  choose r hr u hm hfar using (fun i : ℕ => hbad (i:ℝ))
  obtain ⟨x,_,s,hs,hu⟩ := hK.tendsto_subseq hm
  have hr' : Tendsto (r ∘ s) atTop atTop :=
    (tendsto_atTop_mono hr tendsto_natCast_atTop_atTop).comp hs.tendsto_atTop
  have hf := hseq (r ∘ s) (u ∘ s) x hr' hu
  have hg := cg.continuousAt.tendsto.comp hu
  obtain ⟨N₁,h₁⟩ := Metric.tendsto_atTop.mp hf (ε/2) (half_pos hε)
  obtain ⟨N₂,h₂⟩ := Metric.tendsto_atTop.mp hg (ε/2) (half_pos hε)
  let n := max N₁ N₂
  have H := dist_triangle (g (u (s n))) (g x) (F (r (s n)) (u (s n)))
  rw [dist_comm (g x) (F _ _)] at H
  have t₁ : dist (F (r (s n)) (u (s n))) (g x) < ε/2 := h₁ n (le_max_left _ _)
  have t₂ : dist (g (u (s n))) (g x) < ε/2 := h₂ n (le_max_right _ _)
  exact (not_lt_of_ge (hfar (s n))) (H.trans_lt (by linarith only [t₁,t₂]))

namespace Triangular

/-- Only families of two paths are needed. The conditions are exactly
those entering the actual common spatial vague limits and Eq. (10). -/
def JointWindowInputs : Prop :=
  ∀ (lam : ℝ) (P : Bool → NearCriticalSpatialPath lam), ∃ B,
    SpatialFiniteTailBound P B ∧ (∀ L : ℝ, ∃ K ≥ L, GoodSpatialCutoff P K) ∧
    ∀ s a b, 0 < a → a < b → HasWindowEq10 (P s) a b

def WindowPathLimit {lam : ℝ} (P : NearCriticalSpatialPath lam) (f : ℝ → ℝ) : Prop :=
  ∀ j {a b : ℝ}, 0 < a → a < b → TendstoUniformlyOn (fun R x : ℝ =>
    windowMassValue (P.p R) R j ⌊R^volumeExponent*x⌋₊) (iteratedDeriv j f) atTop (Icc a b)

private theorem exists_windowProfile_pair (h : JointWindowInputs) {lam : ℝ}
    (P Q : NearCriticalSpatialPath lam) :
    ∃ f : ℝ → ℝ, ContDiffOn ℝ ∞ f (Ioi 0) ∧ (∀ x > 0, 0 ≤ f x) ∧
      WindowPathLimit P f ∧ WindowPathLimit Q f := by
  let pair (i : Bool) := if i then Q else P
  obtain ⟨B,hTail,hGood,hEq⟩ := h lam pair
  obtain ⟨f,hf,hn,_,hF⟩ := nearCritical_positive_profile_eq11 pair hTail hGood hEq
  exact ⟨f,hf,hn,hF false,hF true⟩

private theorem windowPathLimit_unique {lam : ℝ} {P : NearCriticalSpatialPath lam}
    {f g : ℝ → ℝ} (hf : WindowPathLimit P f) (hg : WindowPathLimit P g) :
    EqOn f g (Ioi (0:ℝ)) := by
  intro x hx
  have h₁ : 0 < x/2 := half_pos hx
  have h₂ : x/2 < x+1 := by linarith [show 0 < x from hx]
  have h₃ : x ∈ Icc (x/2) (x+1) := ⟨by linarith [show 0 < x from hx],(lt_add_one _).le⟩
  have H := tendsto_nhds_unique ((hf 0 h₁ h₂).tendsto_at h₃) ((hg 0 h₁ h₂).tendsto_at h₃)
  simpa only [iteratedDeriv_zero] using H

theorem exists_nearCritical_common_profiles (h : JointWindowInputs) :
    ∃ f : ℝ → ℝ → ℝ,
      (∀ lam, ContDiffOn ℝ ∞ (f lam) (Ioi 0)) ∧ (∀ lam x, 0 < x → 0 ≤ f lam x) ∧
      ∀ lam (P : NearCriticalSpatialPath lam), WindowPathLimit P (f lam) := by
  have canon (lam : ℝ) := exists_windowProfile_pair h
    (constantNearCriticalPath lam) (constantNearCriticalPath lam)
  choose f hf hn hfc _ using canon
  refine ⟨f,hf,hn,?_⟩
  intro lam P
  obtain ⟨g,_,_,hg₀,hg⟩ := exists_windowProfile_pair h (constantNearCriticalPath lam) P
  have same := windowPathLimit_unique hg₀ (hfc lam)
  intro j a b ha hab
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hg j ha hab) ε hε] with R hR x hx
  rw [← same.iteratedDeriv_of_isOpen isOpen_Ioi j (ha.trans_le hx.1)]
  exact hR x hx

def nearCriticalWindowObservation (j : ℕ) (R : ℝ) (u : ℝ × PositiveScaledVolume) : ℝ :=
  windowMassValue (nearCriticalProbability u.1 R) R j ⌊R^volumeExponent*u.2.val⌋₊

private theorem windowPathLimit_moving_volume {lam : ℝ} {P : NearCriticalSpatialPath lam}
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Ioi 0)) (limit : WindowPathLimit P f)
    (j : ℕ) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {v : ℕ → PositiveScaledVolume} {x : PositiveScaledVolume} (hv : Tendsto v atTop (𝓝 x)) :
    Tendsto (fun n => windowMassValue (P.p (r n)) (r n) j ⌊(r n)^volumeExponent*(v n).val⌋₊)
      atTop (𝓝 (iteratedDeriv j f x.val)) := by
  let a := x.val/2
  let b := x.val+1
  have hx : 0 < x.val := x.property
  have ha : 0 < a := half_pos hx
  have hab : a < b := by dsimp [a,b]; linarith
  have hWin : ∀ᶠ n in atTop, (v n).val ∈ Icc a b := by
    have H := (continuous_subtype_val.tendsto x).comp hv
    exact (H.eventually (Ioo_mem_nhds (by dsimp [a]; linarith) (lt_add_one x.val))).mono
      (fun _ hn => Ioo_subset_Icc_self hn)
  have hd : ContinuousOn (iteratedDeriv j f) (Ioi 0) := by
    apply (hf.continuousOn_iteratedDerivWithin (m := j) (by simp) isOpen_Ioi.uniqueDiffOn).congr
    exact (iteratedDerivWithin_of_isOpen isOpen_Ioi).symm
  have hCont : Continuous (fun x : PositiveScaledVolume => iteratedDeriv j f x.val) :=
    continuousOn_iff_continuous_domRestrict.mp hd
  let G (n : ℕ) := windowMassValue (P.p (r n)) (r n) j ⌊(r n)^volumeExponent*(v n).val⌋₊
  let L (n : ℕ) := iteratedDeriv j f (v n).val
  have err : Tendsto (fun n => G n-L n) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hr.eventually (Metric.tendstoUniformlyOn_iff.mp (limit j ha hab) ε hε),hWin]
      with n h hn
    have H := h _ hn
    rw [dist_comm,Real.dist_eq] at H
    simpa only [Real.dist_eq,sub_zero,G,L] using H
  have hL : Tendsto L atTop (𝓝 (iteratedDeriv j f x.val)) := (hCont.tendsto x).comp hv
  simpa only [zero_add,sub_add_cancel,G] using err.add hL

theorem nearCritical_moving_window_profile
    {f : ℝ → ℝ → ℝ} (hf : ∀ lam, ContDiffOn ℝ ∞ (f lam) (Ioi 0))
    (hPath : ∀ lam (P : NearCriticalSpatialPath lam), WindowPathLimit P (f lam))
    (j : ℕ) (r : ℕ → ℝ) (u : ℕ → ℝ × PositiveScaledVolume) (x : ℝ × PositiveScaledVolume)
    (hr : Tendsto r atTop atTop) (hu : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun n => nearCriticalWindowObservation j (r n) (u n)) atTop
      (𝓝 (iteratedDeriv j (f x.1) x.2.val)) := by
  apply tendsto_of_subseq_tendsto
  intro n hn
  obtain ⟨s,hs,hMono⟩ := strictMono_subseq_of_tendsto_atTop (hr.comp hn)
  have ht := hn.comp hs.tendsto_atTop
  have huv := hu.comp ht
  have hL := (continuous_fst.tendsto x).comp huv
  obtain ⟨P,hP⟩ := exists_nearCriticalPath_of_strictMono_sequence hMono hL
  have H := windowPathLimit_moving_volume (hf x.1) (hPath x.1 P)
    j (hr.comp ht) ((continuous_snd.tendsto x).comp huv)
  refine ⟨s, H.congr (fun i => ?_)⟩
  change windowMassValue (P.p ((r ∘ n ∘ s) i)) ((r ∘ n ∘ s) i) j
      ⌊((r ∘ n ∘ s) i)^volumeExponent*(u (n (s i))).2.val⌋₊ = _
  rw [show (r ∘ n ∘ s) i = ((r ∘ n) ∘ s) i by rfl,hP i]
  rfl

theorem nearCritical_joint_window_profile (h : JointWindowInputs) :
    ∃ f : ℝ → ℝ → ℝ,
      (∀ lam, ContDiffOn ℝ ∞ (f lam) (Ioi 0)) ∧ (∀ lam x, 0 < x → 0 ≤ f lam x) ∧
      (∀ lam (P : NearCriticalSpatialPath lam), WindowPathLimit P (f lam)) ∧
      (∀ j, Continuous (fun x : ℝ × PositiveScaledVolume => iteratedDeriv j (f x.1) x.2.val)) ∧
      ∀ j (K : Set (ℝ × PositiveScaledVolume)), IsCompact K →
        TendstoUniformlyOn (nearCriticalWindowObservation j)
          (fun x => iteratedDeriv j (f x.1) x.2.val) atTop K := by
  obtain ⟨f,hf,hn,hPath⟩ := exists_nearCritical_common_profiles h
  refine ⟨f,hf,hn,hPath,fun j => ?_,fun j K hK => ?_⟩
  · exact continuous_of_moving_parameter (fun n : ℕ => nearCriticalWindowObservation j n) _
      (fun n u x hr hu => nearCritical_moving_window_profile hf hPath j _ u x
        (tendsto_natCast_atTop_atTop.comp hr) hu)
  · exact uniformOn_compact_real_of_moving_parameter _ _
      (nearCritical_moving_window_profile hf hPath j) hK

#print axioms nearCritical_joint_window_profile

end Triangular
end KiwiLean.R404

