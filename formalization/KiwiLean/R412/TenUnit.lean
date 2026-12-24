import KiwiLean.R412.StubApproach

/-!
# R412: the ten-unit inverse estimate after the fold

Use the local-link dichotomy with one unit of slack, to avoid
assuming attainment of the path infimum. Both endpoint payments
are uniformly bounded. The case of a single unbroken long piece
is handled directly in the old coordinate.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

variable {V E X Y Z : Type*} [MetricSpace Y] [MetricSpace Z]

namespace Diagram.Bent

variable {H : Diagram V E} {O : Host Y E} {q : V → Y} {S : Finset E} {h : ℕ}
  {T : Host Z E} {p : V → Z} {G : SimpleGraph X}
  {R : Finset E} {F : Interpolation G Y} {B : H.Bent O S h T p} {D : ℝ} {x y : X}
  (u : B.Slot F x) (v : B.Slot F y)
  (A : H.Intrinsic O q) (L : H.Fold O.length S h T p)
  {r : ℝ} (hg : G.Connected) (hh : 2 ≤ h)
  (hd : 0 ≤ D) (hr : D ≤ r) (hinv : ∀ i j, gd G i j ≤ D*dist (F.send i) (F.send j))
  (hs : ∀ e ∈ S, Spread.small G (Spread.cloud O F.send) r e)

include A L hg hh hd hr hinv hs

theorem Slot.same (he : u.face.1 = v.face.1) (ha : |u.atNew-v.atNew| ≤ 11) :
    gd G x y ≤ 3*(h:ℝ)*r + 2*(D*(11*((h:ℝ)+1)+1)) := by
  by_cases hf : u.face.1 ∈ S
  · have hu : u.old ∈ S := by
      by_contra hn
      exact hn ((u.long A hn).1 ▸ hf)
    have hv : v.old ∈ S := by
      by_contra hn
      rw [he,(v.long A hn).1] at hf
      exact hn hf
    have hc := (u.short hu).2
    rw [he] at hc
    exact (A.toPointed.component hg L.size hh hd hr hinv hs
      (hc.trans (v.short hv).2.symm) (u.touches hu) (v.touches hv)).trans
        (le_add_of_nonneg_right (by positivity))
  have hu : u.old ∉ S := fun k => hf (u.short k).1
  have hv : v.old ∉ S := fun k => hf (he.symm ▸ (v.short k).1)
  obtain ⟨hu₁,hu₂⟩ := u.long A hu
  obtain ⟨hv₁,hv₂⟩ := v.long A hv
  rw [hu₂,hv₂] at ha
  have hl := lipschitzWith_iff_dist_le_mul.mp (O.lip u.old) u.atOld v.atOld
  rw [NNReal.coe_one,one_mul,Real.dist_eq] at hl
  have hc : u.old = v.old := hu₁.symm.trans (he.trans hv₁)
  refine (hinv _ _).trans ?_
  rw [u.before,v.before,← hc]
  refine (mul_le_mul_of_nonneg_left (hl.trans (unscale ha)) hd).trans ?_
  have h₀ := hd.trans hr
  linarith [show 0 ≤ (h:ℝ)*r by positivity,show 0 ≤ D*(h:ℝ) by positivity]

theorem local_link (hR : R ⊆ S)
    (hl : (H.stub R).LocalLink T.length S u.face.1 u.atNew v.face.1 v.atNew 11) :
    gd G x y ≤ 3*(h:ℝ)*r + 2*(D*(11*((h:ℝ)+1)+1)) := by
  rcases hl with ⟨he,ha⟩ | ⟨a,b,s,t,hu,hv,hc,ha⟩
  · exact u.same v A L hg hh hd hr hinv hs he ha
  obtain ⟨i,j,hj,hi,hx⟩ := u.approach A L hR hd hinv hu (by linarith [abs_nonneg (v.atNew-t)])
  obtain ⟨k,l,hl,hk,hy⟩ := v.approach A L hR hd hinv hv (by linarith [abs_nonneg (u.atNew-s)])
  have ht := A.toPointed.component hg L.size hh hd hr hinv hs
    (hj.trans (hc.project.trans hl.symm)) hi hk
  rw [gd_sym] at hy
  linarith [gd_tri hg x i y,gd_tri hg i k y]

theorem close {p' : V ⊕ R → Z} (hR : R ⊆ S) (ht : (H.stub R).Intrinsic T p')
    (hl : ∀ e ∉ S, 11*((h:ℝ)+1) ≤ O.length e)
    (hxy : dist ((B.push F).send x) ((B.push F).send y) ≤ 10) :
    gd G x y ≤ (10^6 * (h:ℝ)^2 * r)/10 := by
  obtain ⟨i⟩ := B.slot F A x
  obtain ⟨j⟩ := B.slot F A y
  rw [i.output,j.output] at hxy
  have hc (e : E) (he : e ∉ S) : (11:ℝ) ≤ T.length e := by
    rw [L.retained he,le_div_iff₀ (by positivity : 0 < (h:ℝ)+1)]
    exact hl _ he
  have ha := ht.nearby i.onNew j.onNew (hxy.trans_lt (by norm_num : (10:ℝ) < 11)) hc
  refine (local_link i j A L hg hh hd hr hinv hs hR ha).trans ?_
  have hh' : 2 ≤ (h:ℝ) := by exact_mod_cast hh
  have hp : 3*(h:ℝ) + 2*(11*((h:ℝ)+1)+1) ≤ 10^6*(h:ℝ)^2/10 := by nlinarith
  linarith [mul_le_mul_of_nonneg_right hp (hd.trans hr),
    mul_le_mul_of_nonneg_right hr (show 0 ≤ 11*((h:ℝ)+1)+1 by positivity)]

end Diagram.Bent
end KiwiLean.R412.Routing
