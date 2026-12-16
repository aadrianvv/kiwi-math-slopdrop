import KiwiLean.R412.ClockStage
import KiwiLean.R412.LiftedTests

/-!
# R412: the local separation (L11) at the actual level

Both padded partitions are selected at the point under consideration.
The previous carrier is an input: one needs padding only at scale u.
The blocked-point input is the one-sided large-separation implication,
not a reverse estimate comparing the chosen lift with the base.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Bump
open Threshold

structure Scales (M : ℕ) (s α θ v u : ℝ) : Prop where
  level_pos : 0 < s
  alpha_pos : 0 < α
  theta_pos : 0 < θ
  width_pos : 0 < v
  small_pos : 0 < u
  raw_pad : θ ≤ (α/2)/(8*M)
  raw_near : θ ≤ α/4
  small_profile : u ≤ v
  profile_pad : u ≤ v/(8*M)
  retained : u ≤ 24*s*θ/25
  small_level : u ≤ s

variable {X T I : Type*} [Fintype X] [Fintype T] {M : ℕ} {L : Level X T}
  {c : Colors X T M} {A : Family I X} {s α θ v u K : ℝ}

theorem Level.local_test (z : X) (hsc : Scales M s α θ v u)
    (hvalid : L.valid c v α) (hk : 0 < K) (hp : L.payable A K)
    {t : T} {x y : X}
    (hc : ∀ w, w ∉ L.carriers t → u ≤ pdist L.previous x w)
    (hblock : ∀ w ∈ L.blocked, α/2 ≤ pdist (L.path t) w y → 4*v ≤ pdist L.profile w y)
    (hfar : α ≤ pdist (L.path t) x y) :
    u ≤ pdist (L.metric c A z θ (100*K/θ) s) x y := by
  obtain ⟨q,hq⟩ := hvalid.1.2.1 x
  obtain ⟨p,hp'⟩ := (hvalid.2 t).2.1 x
  let P := L.patch c t q (c.outer q x) p
  let i : Slot X T M := (t,q,c.outer q x,p,P.color x)
  obtain ⟨_,hg,hb⟩ := L.controls c A z θ (100*K/θ) s x y
  refine le_trans (P.local_separation A z hsc.theta_pos hk hsc.level_pos.le hsc.retained hsc.raw_near
    hsc.small_profile hsc.width_pos (hp t) hc ?_ ?_ ?_ ?_ ?_ hfar) (max_le hg (hb i))
  · intro w hw
    by_contra! h
    exact hw (mem_filter.mpr ⟨mem_univ _,hq w (h.le.trans hsc.profile_pad)⟩)
  · intro w hw
    have hh := (mem_filter.mp (mem_inter.mp hw).2).2
    exact hvalid.1.1 q x w hh.symm
  · intro w _ h
    exact hp' w (h.trans hsc.raw_pad)
  · intro w _ h
    exact ((hvalid.2 t).1 p x w h.symm).trans (by linarith [hsc.alpha_pos])
  · exact fun w _ hw => hblock w hw

theorem Level.path_small (z : X) (hsc : Scales M s α θ v u)
    (hvalid : L.valid c v α) (hk : 0 < K) (hp : L.payable A K)
    {t : T} {x y : X}
    (hc : ∀ w, w ∉ L.carriers t → u ≤ pdist L.previous x w)
    (hblock : ∀ w ∈ L.blocked, α/2 ≤ pdist (L.path t) w y → 4*v ≤ pdist L.profile w y)
    (hxy : pdist (L.metric c A z θ (100*K/θ) s) x y < u) :
    pdist (L.path t) x y < α :=
  lt_of_not_ge fun hf => hxy.not_ge (Level.local_test z hsc hvalid hk hp hc hblock hf)

end KiwiLean.R412.Bump
