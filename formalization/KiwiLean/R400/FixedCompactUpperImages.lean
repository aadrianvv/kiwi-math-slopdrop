import KiwiLean.R400.FixedHalfPlaneSchwarz
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp

/-!
# A compactly based holomorphic upper map has compact interior images

For two compact source sets, the norm of the centered Cayley coordinate
has a maximum strictly below one. The two-point Schwarz inequality
then sends a compact set of allowed base values and that smaller
closed disk into a common compact subset of the upper half-plane.
-/

namespace KiwiLean.R400.FixedCompactUpperImages

open Complex Set Metric
open scoped ComplexConjugate
open FixedHalfPlaneSchwarz

private theorem to_denom {p z : ℂ} (hp : 0<p.im) (hz : 0<z.im) : z-conj p≠0 := by
  intro e
  have eq := congrArg Complex.im (sub_eq_zero.mp e)
  rw [conj_im] at eq
  linarith

private theorem from_denom {u : ℂ} (hu : ‖u‖<1) : 1-u≠0 := by
  intro e
  have h : u=1 := (sub_eq_zero.mp e).symm
  rw [h,norm_one] at hu
  exact (lt_irrefl _ hu)

private theorem from_to {p z : ℂ} (hp : 0<p.im) (hz : 0<z.im) :
    fromUnit p (toUnit p z)=z := by
  have dn := to_denom hp hz
  have dn' : 1-(z-p)/(z-conj p)≠0 := from_denom (toUnit_norm_lt hp hz)
  change (p-(z-p)/(z-conj p)*conj p)/(1-(z-p)/(z-conj p))=z
  apply (div_eq_iff dn').2
  field_simp [dn]
  ring

theorem halfPlane_two_point_schwarz {G : ℂ→ℂ}
    (analytic : AnalyticOnNhd ℂ G {z : ℂ | 0<z.im})
    (upper : ∀ z : ℂ, 0<z.im → 0<(G z).im)
    {p z : ℂ} (hp : 0<p.im) (hz : 0<z.im) :
    ‖toUnit (G p) (G z)‖≤‖toUnit p z‖ := by
  let H := fun u => toUnit (G p) (G (fromUnit p u))
  have h0 : H 0=0 := by simp [H,toUnit,fromUnit]
  have dif : DifferentiableOn ℂ H (ball (0:ℂ) 1) := by
    intro u hu
    have un : ‖u‖<1 := by simpa only [mem_ball,dist_zero_right] using hu
    have ui := fromUnit_upper hp un
    have a : DifferentiableAt ℂ (fromUnit p) u :=
      ((differentiableAt_id.mul_const _).const_sub _).div
        (differentiableAt_id.const_sub _) (from_denom un)
    have b : DifferentiableAt ℂ (toUnit (G p)) (G (fromUnit p u)) :=
      (differentiableAt_id.sub_const _).div (differentiableAt_id.sub_const _)
        (to_denom (upper p hp) (upper _ ui))
    exact (b.comp u ((analytic _ ui).differentiableAt.comp u a)).differentiableWithinAt
  have maps : MapsTo H (ball (0:ℂ) 1) (closedBall (0:ℂ) 1) := by
    intro u hu
    have un : ‖u‖<1 := by simpa only [mem_ball,dist_zero_right] using hu
    exact mem_closedBall.mpr (by rw [dist_zero_right]; exact
      (toUnit_norm_lt (upper p hp) (upper _ (fromUnit_upper hp un))).le)
  have bound := Complex.norm_le_norm_of_mapsTo_ball dif maps h0 (toUnit_norm_lt hp hz)
  change ‖toUnit (G p) (G (fromUnit p (toUnit p z)))‖≤‖toUnit p z‖ at bound
  rwa [from_to hp hz] at bound

theorem uniform_compact_upper_images {P Q K : Set ℂ}
    (pc : IsCompact P) (qc : IsCompact Q) (kc : IsCompact K)
    (pn : P.Nonempty) (qn : Q.Nonempty)
    (pUpper : ∀ p∈P, 0<p.im) (qUpper : ∀ q∈Q, 0<q.im) (kUpper : ∀ k∈K, 0<k.im) :
    ∃ C : Set ℂ, IsCompact C ∧ (∀ w∈C, 0<w.im) ∧
      ∀ {G : ℂ→ℂ} {p : ℂ}, AnalyticOnNhd ℂ G {z : ℂ | 0<z.im} →
        (∀ z : ℂ, 0<z.im → 0<(G z).im) → p∈P → G p∈K → MapsTo G Q C := by
  let ratio : ℂ × ℂ→ℝ := fun b => ‖toUnit b.1 b.2‖
  have normC : ContinuousOn ratio (P ×ˢ Q) := by
    apply ContinuousOn.norm
    exact ((continuous_snd.sub continuous_fst).continuousOn.div
      ((continuous_snd.sub (continuous_conj.comp continuous_fst)).continuousOn)
      (fun b hb => to_denom (pUpper _ hb.1) (qUpper _ hb.2)))
  obtain ⟨b,hb,maximal⟩ := (pc.prod qc).exists_isMaxOn (pn.prod qn) normC
  let r := ratio b
  have rlt : r<1 := toUnit_norm_lt (pUpper _ hb.1) (qUpper _ hb.2)
  let image : ℂ × ℂ→ℂ := fun u => fromUnit u.1 u.2
  let domain := K ×ˢ closedBall (0:ℂ) r
  have domC : IsCompact domain := kc.prod (isCompact_closedBall _ _)
  have diskNorm (u : ℂ × ℂ) (hu : u∈domain) : ‖u.2‖<1 :=
    ((by simpa only [dist_zero_right] using mem_closedBall.mp hu.2 : ‖u.2‖≤r)).trans_lt rlt
  have imgC : ContinuousOn image domain := by
    exact ((continuous_fst.sub (continuous_snd.mul (continuous_conj.comp continuous_fst))).continuousOn.div
      ((continuous_const.sub continuous_snd).continuousOn) (fun u hu => from_denom (diskNorm u hu)))
  refine ⟨image '' domain,domC.image_of_continuousOn imgC,?_,?_⟩
  · rintro _ ⟨u,hu,rfl⟩
    exact fromUnit_upper (kUpper _ hu.1) (diskNorm u hu)
  · intro G p analytic upper hp hBase q hq
    have bound := (halfPlane_two_point_schwarz analytic upper (pUpper p hp) (qUpper q hq)).trans
      (maximal (show (p,q)∈P ×ˢ Q from ⟨hp,hq⟩))
    refine ⟨(G p,toUnit (G p) (G q)),⟨hBase,mem_closedBall.mpr ?_⟩,?_⟩
    · rwa [dist_zero_right]
    · exact from_to (upper _ (pUpper _ hp)) (upper _ (qUpper _ hq))

end KiwiLean.R400.FixedCompactUpperImages
