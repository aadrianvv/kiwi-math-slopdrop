import KiwiLean.R406.TailSelection
import KiwiLean.R406.CoupledLimit
import KiwiLean.R406.ShapeDichotomy

/-! The flat alternative is impossible at a scale where there is a
positive zero. Connectedness propagates this exclusion to every sequence
of scales tending to infinity. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate

namespace Scaling

def model (a d : ℝ) (z : ℂ) : ℂ := d * Complex.exp (sectorOrder a * z)

lemma PowerShape.one {P : ℂ → ℂ} {a : ℝ} (h : PowerShape P a 1) :
    (P 1).re = exp (sectorOrder a) := by simpa using h.axis 1

namespace Coupled
variable {a : ℝ} {n : ℕ} {g C A : ℂ → ℂ} (J : Coupled a n g C A)
include J

lemma limits {u : Ultrafilter ℝ} (hu : (u : Filter ℝ) ≤ atTop) :
    ∃ P Q, Tracks (u : Filter ℝ) (level g) g P ∧ Tracks (u : Filter ℝ) (level g) C Q ∧
      Join a (2*n) P Q := by
  obtain ⟨P,S,tP⟩ := J.main.limit J.main.level_big J.main.compatible u hu
  obtain ⟨Q,T,tQ⟩ := J.factor.limit J.main.level_big J.compatible u hu
  exact ⟨P,Q,tP,tQ,J.joined hu tP tQ S T⟩

lemma avoid_midpoint {b : ℝ} (bl : 1 < b) (bh : b < exp (sectorOrder a)) :
    ∀ᶠ r in atTop, deviation g b r ≠ 0 := by
  by_contra h
  obtain ⟨u,hu,eq⟩ := ultraselect (p := fun r => deviation g b r = 0) h
  obtain ⟨P,Q,tP,_,H⟩ := J.limits hu
  have E := J.main.deviation_limit b hu tP
  have K : Tendsto (fun r => deviation g b r / level g r) (u : Filter ℝ) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eq] with r hr
    rw [hr,zero_div]
  have e := sub_eq_zero.mp (tendsto_nhds_unique E K)
  rcases H.dichotomy with h|h
  · exact bl.ne ((h.1 1 (by simp [strip,pi_pos])).symm.trans e)
  exact bh.ne (e.symm.trans h.1.one)

lemma positive_midpoint {b : ℝ} (bl : 1 < b) (bh : b < exp (sectorOrder a)) :
    ∀ᶠ r in atTop, 0 < deviation g b r := by
  apply positive_tail (J.main.deviation_cont b) (J.avoid_midpoint bl bh)
  obtain ⟨u,hu,hr⟩ := ultraselect J.main.frequent_zeros
  obtain ⟨P,Q,tP,tQ,H⟩ := J.limits hu
  have E := J.main.deviation_limit b hu tP
  rcases H.dichotomy with h|h
  · exact (H.degree.ne' (h.2.symm.trans (J.root_zero hu tQ hr))).elim
  rw [h.1.one] at E
  have pos : ∀ᶠ r in (u : Filter ℝ), 0 < deviation g b r := by
    filter_upwards [E.eventually (lt_mem_nhds (sub_pos.mpr bh)),
      (J.main.level_big.eventually (eventually_gt_atTop 0)).filter_mono hu] with r rp lp
    exact (div_pos_iff_of_pos_right lp).mp rp
  exact pos.frequently.filter_mono hu

lemma ultralimit {u : Ultrafilter ℝ} (hu : (u : Filter ℝ) ≤ atTop) :
    Tracks (u : Filter ℝ) (level g) g (model a 1) ∧
    Tracks (u : Filter ℝ) (level g) C (model a (2*n / weight a)) := by
  obtain ⟨P,Q,tP,tQ,H⟩ := J.limits hu
  rcases H.dichotomy with h|h
  · obtain ⟨b,bl,bh⟩ := exists_between (one_lt_exp_iff.mpr J.angle.order_pos)
    have E := J.main.deviation_limit b hu tP
    rw [h.1 1 (by simp [strip,pi_pos])] at E
    have nonneg : 0 ≤ 1 - b := by
      apply ge_of_tendsto E
      apply Eventually.filter_mono hu
      filter_upwards [J.positive_midpoint bl bh,
        J.main.level_big.eventually (eventually_gt_atTop 0)] with r rp lp
      exact (div_pos rp lp).le
    linarith
  constructor
  · intro z hz
    rw [show model a 1 z = P z from (h.1 z hz).symm]
    exact tP z hz
  intro z hz
  rw [show model a (2*n / weight a) z = Q z from (h.2 z hz).symm]
  exact tQ z hz

theorem tracks :
    Tracks atTop (level g) g (model a 1) ∧
    Tracks atTop (level g) C (model a (2*n / weight a)) :=
  ⟨fun z hz => (tendsto_iff_ultrafilter _ _ _).mpr (fun _ hu => (J.ultralimit hu).1 z hz),
    fun z hz => (tendsto_iff_ultrafilter _ _ _).mpr (fun _ hu => (J.ultralimit hu).2 z hz)⟩

end Coupled
end Scaling
end KiwiLean.R406
