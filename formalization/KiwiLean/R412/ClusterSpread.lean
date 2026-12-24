import KiwiLean.R412.SpreadGap
import KiwiLean.R412.ShortRoute
import KiwiLean.R412.Interpolation

/-!
# R412: the short component diameter estimate

An endpoint sample is chosen for every original vertex. On a
short edge the two endpoint samples are in its spread set; use
the nonrepeating connector to chain these inequalities. Isolated
components are included by the inverse estimate at a single point.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

variable {V E X Y : Type*} [MetricSpace Y] (H : Diagram V E) (T : Host Y E)
  (p : V → Y) {G : SimpleGraph X} (F : Interpolation G Y)

structure Diagram.Pointed : Prop where
  nn : ∀ e, 0 ≤ T.length e
  start : ∀ e, T.atPos e 0 = p (H.src e)
  finish : ∀ e, T.atPos e (T.length e) = p (H.dst e)

def Spread.Touches (S : Finset E) (v : V) (x : X) :=
  dist (F.send x) (p v) ≤ 1 ∨
    ∃ e ∈ S, (H.src e = v ∨ H.dst e = v) ∧ x ∈ Spread.cloud T F.send e

theorem Spread.sample (y : Y) : ∃ x, dist (F.send x) y ≤ 1 := by
  obtain ⟨x,z,t,ht,rfl⟩ := F.covers y
  refine ⟨x,?_⟩
  rw [← F.start x z]
  have h := lipschitzWith_iff_dist_le_mul.mp (F.speed x z) 0 t
  rw [NNReal.coe_one,one_mul,Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg ht.1] at h
  exact h.trans ht.2

namespace Diagram.Pointed

variable {H T p F} {S : Finset E} {r D : ℝ} (A : H.Pointed T p)
  {e : E} {x : X} {v : V}

include A

theorem at_end (hv : H.src e = v ∨ H.dst e = v) (hx : dist (F.send x) (p v) ≤ 1) :
    x ∈ Spread.cloud T F.send e := by
  rcases hv with rfl|rfl
  · exact ⟨0,⟨le_rfl,A.nn e⟩,by rwa [A.start]⟩
  exact ⟨_,⟨A.nn e,le_rfl⟩,by rwa [A.finish]⟩

theorem component (hg : G.Connected) {h : ℕ} (hc : S.card ≤ h) (hh : 2 ≤ h)
    (hd : 0 ≤ D) (hr : D ≤ r) (hinv : ∀ x z, gd G x z ≤ D*dist (F.send x) (F.send z))
    (hs : ∀ e ∈ S, Spread.small G (Spread.cloud T F.send) r e)
    {u v : V} (hrout : H.Linked S u v)
    {x y : X} (hx : Spread.Touches H T p F S u x) (hy : Spread.Touches H T p F S v y) :
    gd G x y ≤ 3*(h:ℝ)*r := by
  choose a ha using fun w : V => Spread.sample F (p w)
  have h₀ (w : V) (z : X) (hz : Spread.Touches H T p F S w z) :
      gd G z (a w) ≤ 2*r := by
    rcases hz with hh'|⟨e,he,hv,hz⟩
    · have h' := dist_triangle (F.send z) (p w) (F.send (a w))
      rw [dist_comm (p w)] at h'
      have h₂ : dist (F.send z) (F.send (a w)) ≤ 2 := by linarith [ha w]
      exact (hinv z _).trans ((mul_le_mul_of_nonneg_left h₂ hd).trans (by linarith))
    exact (hs e he _ hz _ (A.at_end hv (ha w))).trans (by linarith)
  obtain ⟨B,hB,hp⟩ := hrout.route
  have ht : gd G (a u) (a v) ≤ ∑ _e ∈ B, r := by
    let _ := graphMetric hg
    refine hp.bound a (fun _ => r) ?_
    intro e he
    exact hs e (hB he) _ (A.at_end (.inl rfl) (ha _)) _ (A.at_end (.inr rfl) (ha _))
  rw [sum_const,nsmul_eq_mul] at ht
  have hh' : (B.card:ℝ)+4 ≤ 3*(h:ℝ) := by
    exact_mod_cast (show B.card+4 ≤ 3*h by have := card_le_card hB; omega)
  have ht' := h₀ v y hy
  rw [gd_sym] at ht'
  linarith [mul_le_mul_of_nonneg_right hh' (hd.trans hr),h₀ u x hx,
    gd_tri hg x (a u) y,gd_tri hg (a u) (a v) y]

end Diagram.Pointed
end KiwiLean.R412.Routing
