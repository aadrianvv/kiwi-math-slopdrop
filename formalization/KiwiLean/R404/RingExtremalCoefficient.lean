import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic

/-! # A sharp extremal constant from one-way window propagation

No cross-mesh convergence, comparison observable, or compactness
assumption is needed. The coefficient is defined intrinsically by
persistence across all large windows. Both quantifiers in the upper
statement are eventual, not merely frequent. -/
noncomputable section
namespace KiwiLean.R404.RingTransfer
open Filter Set
open scoped Topology

def persists (H : ℝ → ℝ → ℝ → Prop) (k : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℝ in atTop, H n ε k

theorem extremal_coefficient (H : ℝ → ℝ → ℝ → Prop)
    (loose : ∀ {n t s k : ℝ}, 0 ≤ k → t ≤ s → H n t k → H n s k)
    (down : ∀ {n t k l : ℝ}, 0 ≤ l → l ≤ k → H n t k → H n t l)
    (seed : ∃ k : ℝ, 0 < k ∧ persists H k)
    (bound : BddAbove {k : ℝ | 0 ≤ k ∧ persists H k})
    (move : ∀ D : ℝ, 1 < D → D ≤ 2 → ∀ᶠ t in 𝓝[>] (0:ℝ),
      ∀ᶠ n : ℝ in atTop, ∀ᶠ m : ℝ in atTop,
        ∀ k : ℝ, 0 ≤ k → H n (4*t) (D*k) → H m (t/2) k) :
    ∃ c : ℝ, 0 < c ∧
       (∀ k : ℝ, 0 ≤ k → k < c → persists H k) ∧
       (∀ k : ℝ, c < k → ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ n : ℝ in atTop, ¬ H n t k) := by
  let S := {k : ℝ | 0 ≤ k ∧ persists H k}
  obtain ⟨b,bp,good⟩ := seed
  have B : b ∈ S := ⟨bp.le,good⟩
  let c := sSup S
  have cp : 0 < c := bp.trans_le (le_csSup bound B)
  refine ⟨c,cp,?_,?_⟩
  · intro l lp lc
    obtain ⟨w,ws,near⟩ := exists_lt_of_lt_csSup (s:=S) ⟨b,B⟩ lc
    intro ε ep
    exact (ws.2 ε ep).mono fun n hn => down lp near.le hn
  intro k ck
  have kp := cp.trans ck
  by_contra no
  have bad : ∃ᶠ s in 𝓝[>] (0:ℝ), ∃ᶠ n : ℝ in atTop, H n s k := by
    simpa only [not_eventually,not_not] using no
  let l := max ((c+k)/2) (k/2)
  have cl : c < l := lt_of_lt_of_le (by linarith : c < (c+k)/2) (le_max_left ..)
  have lk : l < k := max_lt (by linarith) (half_lt_self kp)
  have lp : 0 < l := cp.trans cl
  let D := k/l
  have d1 : 1 < D := (one_lt_div lp).mpr lk
  have d2 : D ≤ 2 := (div_le_iff₀ lp).mpr (by linarith only [le_max_right ((c+k)/2) (k/2)])
  have cancel : D*l = k := div_mul_cancel₀ _ lp.ne'
  have lasts : persists H l := by
    intro ε ep
    have tpos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
    have ts := (move D d1 d2).and (tpos.and
      ((eventually_lt_nhds (show 0 < ε by exact ep)).filter_mono nhdsWithin_le_nhds))
    obtain ⟨t,relay,tp,tiny⟩ := ts.exists
    have tp : 0 < t := tp
    have small : ∀ᶠ s in 𝓝[>] (0:ℝ), s < 4*t :=
      (eventually_lt_nhds (by linarith : 0 < 4*t)).filter_mono nhdsWithin_le_nhds
    obtain ⟨s,wit,fit⟩ := (bad.and_eventually small).exists
    obtain ⟨n,here,out⟩ := (wit.and_eventually relay).exists
    filter_upwards [out] with m next
    apply loose lp.le (show t/2 ≤ ε by linarith)
    apply next l lp.le
    rw [cancel]
    exact loose kp.le fit.le here
  exact cl.not_ge (le_csSup bound (⟨lp.le,lasts⟩ : l ∈ S))

#print axioms extremal_coefficient
end KiwiLean.R404.RingTransfer
