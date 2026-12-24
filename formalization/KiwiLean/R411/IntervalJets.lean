import KiwiLean.R411.JetCompactness
import KiwiLean.R411.PolynomialCap

/-! # Equivalence with derivatives on the closed interval

Extend a continuous highest derivative by constants beyond the endpoints
and integrate back down with matching initial values. This preserves all
the one-sided jets at both endpoints.
-/
noncomputable section
namespace KiwiLean.R411
open Set intervalIntegral Spline
variable {f g : ℝ → ℝ} {a b x τ : ℝ} {m n k : ℕ}

theorem extend_closed_interval (hab : a < b) (hf : ContDiffOn ℝ m f (Icc a b)) :
    ∃ g : ℝ → ℝ, ContDiff ℝ m g ∧ EqOn f g (Icc a b) := by
  induction m generalizing f with
  | zero =>
    let p : ℝ → ℝ := fun x => max a (min b x)
    have hp : Continuous p := continuous_const.max (continuous_const.min continuous_id)
    have hm (x : ℝ) : p x ∈ Icc a b := ⟨le_max_left _ _,max_le hab.le (min_le_left _ _)⟩
    refine ⟨f ∘ p,by simpa using hf.continuousOn.comp_continuous hp hm,?_⟩
    intro x hx
    simp [p,min_eq_right hx.2,max_eq_right hx.1]
  | succ m ih =>
    have hs := uniqueDiffOn_Icc hab
    rw [Nat.cast_succ,contDiffOn_succ_iff_derivWithin hs] at hf
    obtain ⟨h,hh,he⟩ := ih hf.2.2
    let g (x : ℝ) := f a + ∫ y in a..x, h y
    have hg (x : ℝ) : HasDerivAt g (h x) x :=
      (integral_hasDerivAt_right (hh.continuous.intervalIntegrable a x)
        hh.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
        hh.continuous.continuousAt).const_add (f a)
    have hgd : deriv g = h := funext fun x => (hg x).deriv
    have hdiff : Differentiable ℝ g := fun x => (hg x).differentiableAt
    refine ⟨g,by rw [Collar.smooth_succ,hgd]; exact ⟨hdiff,hh⟩,?_⟩
    refine (convex_Icc a b).eqOn_of_fderivWithin_eq hf.1 hdiff.differentiableOn hs ?_
      (left_mem_Icc.mpr hab.le) (by simp [g])
    intro x hx
    apply ContinuousLinearMap.ext_ring
    change derivWithin f (Icc a b) x = derivWithin g (Icc a b) x
    rw [he hx,(hg x).hasDerivWithinAt.derivWithin (hs x hx)]

theorem jets_agree (hg : ContDiff ℝ m g) (he : EqOn f g (Icc (-1:ℝ) 1))
    (hk : k ≤ m) (hx : x ∈ Icc (-1:ℝ) 1) :
    iteratedDerivWithin k f (Icc (-1:ℝ) 1) x = iteratedDeriv k g x :=
  (iteratedDerivWithin_congr he hx).trans
    (iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num))
      (hg.of_le (by exact_mod_cast hk)).contDiffAt hx)

def IntervalJetClass (n : ℕ) (τ : ℝ) (f : ℝ → ℝ) :=
  ContDiffOn ℝ (n-1:ℕ) f (Icc (-1:ℝ) 1) ∧ (∀ x ∈ Icc (-1:ℝ) 1, |f x| ≤ 1) ∧
  ∀ x ∈ Icc (-1:ℝ) 1, ∀ y ∈ Icc (-1:ℝ) 1,
    |iteratedDerivWithin (n-1) f (Icc (-1:ℝ) 1) x -
      iteratedDerivWithin (n-1) f (Icc (-1:ℝ) 1) y| ≤ τ * |x-y|

def intervalJetValues (n k : ℕ) (τ x : ℝ) :=
  {v : ℝ | ∃ f : ℝ → ℝ, IntervalJetClass n τ f ∧
    |iteratedDerivWithin k f (Icc (-1:ℝ) 1) x| = v}

def intervalPointSup (n k : ℕ) (τ x : ℝ) := sSup (intervalJetValues n k τ x)

theorem intervalJetValues_eq (hr : k < n) (hx : x ∈ Icc (-1:ℝ) 1) :
    intervalJetValues n k τ x = jetValues n k τ x := by
  ext v
  constructor
  · rintro ⟨f,hf,rfl⟩
    obtain ⟨g,hg,he⟩ := extend_closed_interval (by norm_num : (-1:ℝ) < 1) hf.1
    refine ⟨g,⟨hg,fun y hy => by rw [←he hy]; exact hf.2.1 y hy,?_⟩,
      congrArg abs (jets_agree hg he (by omega : k ≤ n-1) hx).symm⟩
    intro u hu y hy
    rw [←jets_agree hg he le_rfl hu,←jets_agree hg he le_rfl hy]
    exact hf.2.2 u hu y hy
  rintro ⟨g,hg,rfl⟩
  have he : EqOn g g (Icc (-1:ℝ) 1) := fun _ _ => rfl
  refine ⟨g,⟨hg.1.contDiffOn,hg.2.1,?_⟩,congrArg abs (jets_agree hg.1 he (by omega) hx)⟩
  intro u hu y hy
  rw [jets_agree hg.1 he le_rfl hu,jets_agree hg.1 he le_rfl hy]
  exact hg.2.2 u hu y hy

theorem intervalPointSup_eq (hr : k < n) (hx : x ∈ Icc (-1:ℝ) 1) :
    intervalPointSup n k τ x = pointSup n k τ x :=
  congrArg sSup (intervalJetValues_eq hr hx)

/-- A finite upper bound is available before identifying the maximizing points. -/
theorem jets_bddAbove (hr : k < n) (hx : x ∈ Icc (-1:ℝ) 1) :
    BddAbove (jetValues n k τ x) := by
  let c := max (sigma n) (0.5^n*τ)
  obtain ⟨s,hs,he⟩ := stretch_exists (by omega : 0 < n) (show sigma n ≤ c from le_max_left _ _)
  obtain ⟨v,hv,hm⟩ : ∃ v : ℝ, |v| = 0.5 ∧
      ∀ t ∈ Icc (-1:ℝ) 1, x+v+v*t ∈ Icc (-1:ℝ) 1 := by
    rcases le_total x 0 with h|h
    · exact ⟨0.5,by norm_num,fun t ht =>
        ⟨by linarith [hx.1,ht.1],by linarith [ht.2]⟩⟩
    exact ⟨-0.5,by norm_num,fun t ht =>
      ⟨by linarith [ht.2],by linarith [hx.2,ht.1]⟩⟩
  refine ⟨s^k*D n k/0.5^k,?_⟩
  rintro _ ⟨F,hF,rfl⟩
  have hh := hF.transform (by omega : 0 < n) hm
  rw [hv] at hh
  have hb := (hh.mono (show 0.5^n*τ ≤ c from le_max_right _ _)).left_bound hr hs he
  rw [rescale_jet hF.1 hr,abs_mul,abs_pow,hv,show x+v+v*(-1)=x by ring] at hb
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact hb

theorem intervalPointSup_isLUB (hr : k < n) (hτ : 0 ≤ τ) (hx : x ∈ Icc (-1:ℝ) 1) :
    IsLUB (intervalJetValues n k τ x) (intervalPointSup n k τ x) := by
  rw [intervalPointSup_eq hr hx,intervalJetValues_eq hr hx]
  exact isLUB_csSup (jetValues_nonempty hτ _ _ _) (jets_bddAbove hr hx)

#print axioms intervalJetValues_eq
#print axioms intervalPointSup_isLUB
end KiwiLean.R411
