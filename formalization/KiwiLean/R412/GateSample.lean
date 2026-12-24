import KiwiLean.R412.PinnedGates

/-!
# R412: the crossing score is strictly inside the nominal edge

Use the full deterministic gap to each endpoint, not a uniform
bound on the perturbation. Thus the argument does not require the
perturbation of a distant point to fit a prescribed fixed collar.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Scheme
open Adaptive Bump Perturbation Markers

variable {X J I : Type*} {B L E : Type} [Fintype L] [Fintype X] [Fintype E]
  [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L] (R : Scheme X J I B L E)

def gateEnds (l : L) :=
  let D := R.ruler (R.plan.long l)
  (D.left = R.atlas.gate l ∧ D.right = R.atlas.head l) ∨
    (D.right = R.atlas.gate l ∧ D.left = R.atlas.head l)

namespace Trial

variable {R} (T : R.Trial) (H : R.LocalTests) (U : R.Pins)
  (W : Series T.D (levels (Fintype.card X)) R.M) (σ : Grid X E R.b)
  {l : L} {e : E} {x u : X}

abbrev baseScore (x : X) (e : E) := T.sample W (ChannelMap.identity E) x σ e

theorem noise_budget (hu : R.aux u) :
    |T.baseScore W σ x e - R.amp*T.Bscore e x| ≤ R.lip*pdist T.D x u := by
  let P := ChannelMap.identity E
  let C := W.array (T.reader P R.amp)
  have he := C.score_lipschitz (W.overlap _) x u σ e
  have hf : u ∈ C.forbidden e := R.mem_forbidden.mpr (.inl hu)
  erw [C.forbidden_zero hf σ,sub_self,sub_zero] at he
  have hi : C.initial x e = R.amp*T.Bscore e x := by
    change 0 + 1 * (R.amp*T.Bscore e x) = _
    ring
  rw [hi] at he
  exact he

include H

theorem remote_diff (hr : 10000*R.D ≤ |(R.ruler e).ρ x-(R.ruler e).ρ u|) :
    0 < |T.Bscore e x-T.Bscore e u| := by
  have hd := (R.ruler e).hd
  have hh {a b : X} (h : 10000*R.D ≤ (R.ruler e).ρ b-(R.ruler e).ρ a) :
      0 < T.Bscore e b-T.Bscore e a := by
    apply lt_of_lt_of_le _ (T.score_rise H (e := e) (x := a) (z := b) (by linarith))
    exact mul_pos (zero_lt_one.trans_le H.T_large.1)
      (sub_pos.mpr ((lt_div_iff₀ hd).mpr (by linarith)))
  rcases le_abs.mp hr with h|h
  · exact (hh h).trans_le (le_abs_self _)
  rw [abs_sub_comm]
  exact (hh (a := x) (b := u) (by linarith)).trans_le (le_abs_self _)

theorem inside_budget (hu : R.aux u)
    (hd : pdist T.D x u ≤ |T.Bscore e x - T.Bscore e u|)
    (hr : 10000*R.D ≤ |(R.ruler e).ρ x-(R.ruler e).ρ u|) :
    |T.baseScore W σ x e - R.amp*T.Bscore e x| <
      R.amp*|T.Bscore e x - T.Bscore e u| := by
  have hl : 0 < R.lip := by have := W.pos; unfold lip; positivity
  have ha : R.lip < R.amp := by
    change _ < 1000*(R.b:ℝ)^2*R.lip
    exact lt_mul_of_one_lt_left hl (by nlinarith [T.O.one])
  exact lt_of_le_of_lt (T.noise_budget W σ hu)
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hd hl.le)
      (mul_lt_mul_of_pos_right ha (T.remote_diff H hr)))

include U

theorem open_baseScore (hl : R.atlas.graph.src l = R.atlas.tag x)
    (hg : R.gateEnds l) (hr : R.remote l x) (hr' : R.remote (R.atlas.rev l) x) :
    T.baseScore W σ x (R.plan.long l) ∈ Set.Ioo 0 (R.amp*T.length (R.plan.long l)) := by
  obtain ⟨hd,hd'⟩ := T.pinned_distances H U hl (U.tie l x hl hr)
  have hu := T.inside_budget H W σ (U.gate l) hd hr
  unfold remote at hr'
  rw [R.plan.reverse] at hr'
  have hv := T.inside_budget H W σ (U.gate (R.atlas.rev l)) hd' hr'
  let e := R.plan.long l
  let D := R.ruler e
  let P (a : X) := |T.baseScore W σ x e - R.amp*T.Bscore e x| <
    R.amp*|T.Bscore e x - T.Bscore e a|
  have hp : P D.left ∧ P D.right := by
    rcases hg with ⟨hl,hr⟩|⟨hr,hl⟩
    · exact ⟨hl.symm ▸ (show P (R.atlas.gate l) from hu),
        hr.symm ▸ (show P (R.atlas.head l) from hv)⟩
    exact ⟨hl.symm ▸ (show P (R.atlas.head l) from hv),
      hr.symm ▸ (show P (R.atlas.gate l) from hu)⟩
  obtain ⟨ha,hb⟩ := T.score_bounds H e x
  obtain ⟨ha',hb'⟩ := hp
  unfold P D at ha' hb'
  rw [T.origin,sub_zero,abs_of_nonneg ha] at ha'
  change T.Bscore e x ≤ T.Bscore e (R.ruler e).right at hb
  rw [abs_of_nonpos (sub_nonpos.mpr hb)] at hb'
  change T.baseScore W σ x e ∈ Set.Ioo 0 (R.amp*T.Bscore e (R.ruler e).right)
  exact ⟨by linarith [(abs_lt.mp ha').1],by linarith [(abs_lt.mp hb').2]⟩

end Trial
end KiwiLean.R412.Routing.Scheme
