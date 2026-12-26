import KiwiLean.R406.BroadRecenter
import KiwiLean.R406.FactorLog

/-! Compactness of normalized logarithms on a disk with an arbitrary
basepoint at which the real part is bounded below. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate
open Metric Scaling

namespace Transfer

def disk : Set ℂ := ball 0 1

structure Controlled (u : Filter ℝ) (F : ℝ → ℂ → ℂ) : Prop where
  diff : ∀ᶠ n in u, DifferentiableOn ℂ (F n) disk
  real : ∀ᶠ n in u, (F n 0).im = 0
  upper : ∀ R : ℝ, 0 < R → R < 1 → ∃ K : ℝ, 0 < K ∧
    ∀ᶠ n in u, ∀ z ∈ ball (0:ℂ) R, (F n z).re ≤ K
  anchor : ∃ v ∈ disk, ∀ᶠ n in u, -1 ≤ (F n v).re

theorem Controlled.bounded {u : Filter ℝ} {F : ℝ → ℂ → ℂ} (S : Controlled u F) :
    LocallyBounded u F := by
  intro r rp rl
  obtain ⟨v,hv,lower⟩ := S.anchor
  obtain ⟨R,xR,Rl⟩ := exists_between (max_lt rl (mem_ball_zero_iff.mp hv))
  have rR := (le_max_left _ _).trans_lt xR
  have vR := (le_max_right _ _).trans_lt xR
  have Rp := rp.trans rR
  obtain ⟨K,kp,hK⟩ := S.upper R Rp Rl
  let M := K + 1
  let U := M + 2*(2*M)*(‖v‖/R)/(1-‖v‖/R)
  have ss : 0 < 1 - ‖v‖/R := sub_pos.mpr ((div_lt_one Rp).mpr vR)
  have mp : 0 < M := by unfold M;linarith
  have up : M ≤ U := le_add_of_nonneg_right (by positivity)
  have uu := mp.trans_le up
  have dr := sub_pos.mpr rR
  refine ⟨2*M*r/(R-r) + U*(R+r)/(R-r),by positivity,?_⟩
  filter_upwards [S.diff,S.real,hK,lower] with n dn zn kn ln
  have D := dn.mono (ball_subset_ball Rl.le)
  have B (z : ℂ) (hz : z ∈ ball (0:ℂ) R) : (F n z).re ≤ M :=
    (kn z hz).trans (le_add_of_nonneg_right zero_le_one)
  have E := centered_bound mp Rp vR D B (show -M ≤ (F n v).re by unfold M;linarith)
  have P : ‖F n 0‖ ≤ U := by
    have H : F n 0 = ((F n 0).re:ℂ) := Complex.ext rfl (by rw [zn,Complex.ofReal_im])
    rw [H,Complex.norm_real,norm_eq_abs]
    exact abs_le.mpr ⟨E,(B _ (mem_ball_self Rp)).trans up⟩
  intro z hz
  have L := Complex.borelCaratheodory mp D (show MapsTo (F n) (ball 0 R)
    {w : ℂ | w.re ≤ M} from fun _ h => B _ h) Rp (ball_subset_ball rR.le hz)
  have hr := mem_ball_zero_iff.mp hz
  apply L.trans
  gcongr

lemma normalized_log {f : ℂ → ℂ} (d : DifferentiableOn ℂ f disk)
    (h : ∀ z ∈ disk, f z ≠ 0) (L : ℝ) : ∃ F : ℂ → ℂ, DifferentiableOn ℂ F disk ∧
      (F 0).im = 0 ∧ ∀ z ∈ disk, (F z).re = log ‖f z‖ / L := by
  obtain ⟨P,h0,dP,e⟩ := disk_log one_pos d h
  refine ⟨fun z => (P z + log ‖f 0‖) / L,(dP.add_const _).div_const _,?_,?_⟩
  · simp [h0]
  intro z hz
  rw [Complex.div_ofReal_re,Complex.add_re,Complex.ofReal_re,e _ hz,norm_mul,
    Complex.norm_exp,log_mul (norm_pos_iff.mpr (h _ (mem_ball_self one_pos))).ne'
    (exp_pos _).ne',log_exp,add_comm]

theorem disk_convergence {u : Ultrafilter ℝ} {F : ℝ → ℂ → ℂ} {L : ℝ → ℝ}
    (diff : ∀ᶠ n in (u : Filter ℝ), DifferentiableOn ℂ (F n) disk ∧
      ∀ z ∈ disk, F n z ≠ 0)
    (upper : ∀ R : ℝ, 0 < R → R < 1 → ∃ K : ℝ, 0 < K ∧
      ∀ᶠ n in (u : Filter ℝ), ∀ z ∈ ball (0:ℂ) R, log ‖F n z‖ / L n ≤ K)
    (anchor : ∃ v ∈ disk, ∀ᶠ n in (u : Filter ℝ), -1 ≤ log ‖F n v‖ / L n) :
    ∃ P : ℂ → ℂ, DifferentiableOn ℂ P disk ∧
      TendstoLocallyUniformlyOn (fun n z => log ‖F n z‖ / L n) (fun z => (P z).re)
        (u : Filter ℝ) disk := by
  have E (n : ℝ) : ∃ G : ℂ → ℂ, (DifferentiableOn ℂ (F n) disk ∧ ∀ z ∈ disk, F n z ≠ 0) →
      DifferentiableOn ℂ G disk ∧ (G 0).im = 0 ∧ ∀ z ∈ disk, (G z).re = log ‖F n z‖ / L n := by
    by_cases h : DifferentiableOn ℂ (F n) disk ∧ ∀ z ∈ disk, F n z ≠ 0
    · obtain ⟨G,hG⟩ := normalized_log h.1 h.2 (L n)
      exact ⟨G,fun _ => hG⟩
    exact ⟨0,fun j => (h j).elim⟩
  choose G hG using E
  have H := diff.mono hG
  have C : Controlled (u : Filter ℝ) G := by
    refine ⟨H.mono (fun _ h => h.1),H.mono (fun _ h => h.2.1),?_,?_⟩
    · intro R rp rl
      obtain ⟨K,kp,hK⟩ := upper R rp rl
      refine ⟨K,kp,?_⟩
      filter_upwards [H,hK] with n hn kn
      intro z hz
      rw [hn.2.2 z (ball_subset_ball rl.le hz)]
      exact kn z hz
    obtain ⟨v,hv,V⟩ := anchor
    refine ⟨v,hv,?_⟩
    filter_upwards [H,V] with n hn vn
    rwa [hn.2.2 v hv]
  obtain ⟨P,dP,tP⟩ := disk_limit u C.bounded C.diff
  refine ⟨P,dP,?_⟩
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε ep x hx
  obtain ⟨U,hU,V⟩ := Metric.tendstoLocallyUniformlyOn_iff.mp
    (C.bounded.uniform C.diff tP) ε ep x hx
  refine ⟨U ∩ disk,inter_mem hU self_mem_nhdsWithin,?_⟩
  filter_upwards [H,V] with n hn vn
  intro z hz
  rw [←hn.2.2 z hz.2,Real.dist_eq]
  have e := vn z hz.1
  rw [dist_eq_norm] at e
  exact (Complex.abs_re_le_norm _).trans_lt e

end Transfer
end KiwiLean.R406
