import KiwiLean.R412.AlignedOrder

/-!
# R412: the coordinates of a tested chart have matching signs

An edge with an attached site need not have literally equal coarse
coordinates at that site and the endpoint. Replace each such site
using a forced zero. For an edge with a gap the strict order is
direct. These two alternatives give the upper comparison to the
score difference and the fine-net lower bound in the opposite
direction.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Adaptive

variable {X I B L E : Type*} {n : ℕ} {D : ℝ} {x z : X}

namespace Ruler

variable (R : Ruler X n D)

def sameSite (x u : X) := x = u ∨ R.tied x u
def legTest (x z : X) := R.attached x ∨ R.attached z ∨ 10000*D ≤ |R.ρ x - R.ρ z|

variable {R}

theorem legTest.replace (h : R.legTest x z) :
    ∃ u v, R.sameSite x u ∧ R.sameSite z v ∧
    (R.endpoint u ∨ R.endpoint v ∨ 10000*D ≤ |R.ρ u-R.ρ v|) ∧
    (R.before u v ∨ R.before v u) := by
  rcases h with ⟨u,hu,hx⟩|⟨v,hv,hz⟩|h
  · refine ⟨u,z,hx,.inl rfl,.inl hu,?_⟩
    exact hu.imp (fun hx => .inl hx) (fun hx => .inr (.inl hx))
  · refine ⟨x,v,.inl rfl,hz,.inr (.inl hv),?_⟩
    exact hv.symm.imp (fun hz => .inr (.inl hz)) (fun hz => .inl hz)
  · refine ⟨x,z,.inl rfl,.inl rfl,.inr (.inr h),?_⟩
    rcases le_abs.mp h with hh|hh
    · exact .inr (.inr (.inr (by linarith [R.hd])))
    · exact .inl (.inr (.inr (by linarith [R.hd])))

end Ruler

namespace Sheet
open Threshold Bump Bump.Parameters

variable {N M m : ℕ} {S : Sheet X I B L E N} {e : E} {u v : X}

theorem Tied.swap {g : E → PseudoMetricSpace X} (H : S.Tied g)
    (hx : (S.ruler e).sameSite x u) (hz : (S.ruler e).sameSite z v) :
    pdist (g e) x z = pdist (g e) u v := by
  have he {x u} (h : (S.ruler e).sameSite x u) (w : X) :
      pdist (g e) x w = pdist (g e) u w := by
    rcases h with rfl|h
    · rfl
    have hh := pdist_tri (g e) u x w
    rw [pdist_sym _ u x,H e x u h] at hh
    linarith [pdist_tri (g e) x u w,H e x u h]
  rw [he hx,pdist_sym _ u,he hz,pdist_sym]

namespace Aligned

variable [Fintype L] [DecidableEq L] [Fintype X] {aux : X → Prop} {b T : ℝ}
  {J : S.Columns ↪ Fin m} {y : Point m} {C : Clock X I M N m}
  (O : S.Aligned J aux b y C)

theorem leg_score (F : S.Flats) (ht : 1 ≤ T)
    (hm : 2*(N+1:ℝ)*(S.ruler e).norm ≤ T) (h : (S.ruler e).legTest x z) (a) :
    pdist (O.vector a e) x z ≤ |O.score e T x-O.score e T z| := by
  obtain ⟨u,v,hx,hz,_,he⟩ := h.replace
  have ha {x u : X} (h : (S.ruler e).sameSite x u) : O.score e T x = O.score e T u :=
    h.elim (congrArg (O.score e T)) (O.score_tied e F hm)
  rw [(O.vector_tied F a).swap hx hz,ha hx,ha hz]
  rcases he with h|h
  · rw [abs_sub_comm]
    exact (O.score_incr ht h a).trans (le_abs_self _)
  · rw [pdist_sym]
    exact (O.score_incr ht h a).trans (le_abs_self _)

theorem leg_fine (h : (S.ruler e).legTest x z) (j : Fin (N+1))
    (hl : lam M b/b ≤ pdist (O.chain j e).metric x z) :
    8*b*clockV (S.scale j) (lam M b) b ≤ pdist (O.metric j e) x z := by
  obtain ⟨u,v,hx,hz,hg,_⟩ := h.replace
  have hm : S.Tied (fun f => (O.chain j f).metric) :=
    fun f => (O.valid.directions j f).dist.zero
  rw [hm.swap hx hz] at hl
  rw [(O.tied j).swap hx hz]
  have hk : 0 < (S.K:ℝ) := O.K_eq ▸ O.input.hk
  exact (O.chain j e).eta_fine (O.valid.directions j e).signs (O.hs j).le O.lam_pos
    O.pos hk (O.valid.directions j e).payable hg hl

end Aligned
end Sheet
end KiwiLean.R412.Adaptive
