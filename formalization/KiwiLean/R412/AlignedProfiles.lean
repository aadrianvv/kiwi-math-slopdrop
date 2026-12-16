import KiwiLean.R412.AlignedLayers
import KiwiLean.R412.StarCarrier

/-!
# R412: the exact nets and single-level quotient at an aligned trial

Generate the two sets of anchors from the decoded metric and
sites, not from externally proposed lanes. Re-express costs using
these nets and the actual projected word. Obtain the profile
comparison through the minimizing path of this same trial.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Adaptive.Sheet.Aligned
open Threshold Bump Bump.Parameters

variable {X I B L E : Type*} [Fintype L] [DecidableEq L] [Fintype X]
  {N M m : ℕ} {aux : X → Prop} {b : ℝ} {S : Sheet X I B L E N}
  {J : S.Columns ↪ Fin m} {y : Point m} {C : Clock X I M N m}
  (O : S.Aligned J aux b y C) (j : Fin (N+1)) (e : E)

include O in
theorem one : 1 ≤ b := O.b_eq ▸ O.input.hb
include O in
theorem pos : 0 < b := zero_lt_one.trans_le O.one
include O in
theorem lam_pos : 0 < lam M b := by
  have := O.input.hm
  have := O.pos
  unfold lam alpha
  positivity

theorem hs (O : S.Aligned J aux b y C) (j : Fin (N+1)) : 0 < (S.scale j:ℝ) := by
  have h := O.input.hs j (Nat.le_of_lt_succ j.isLt)
  rwa [O.scales] at h

abbrev chain := (O.valid.directions j e).chain

def spacing (M : ℕ) (b : ℝ) (a : Bool) :=
  if a then 1000*lam M b else lam M b/(10*b)

include O in
theorem step (a : Bool) : 0 < spacing M b a := by
  have := O.lam_pos
  have := O.pos
  unfold spacing
  split <;> positivity

def lane (a : Bool) : Lane X where
  support := S.support e
  J := (O.chain j e).selected (spacing M b a)
  raw := (O.chain j e).restricted (spacing M b a)
  D := S.D
  ε := spacing M b a
  order := (O.chain j e).expanded (O.step a)
  s := S.scale j
  hs := O.hs j

@[instance_reducible] def metric :=
  (O.chain j e).eta (S.labels.onSupport (S.support e)) (O.hs j).le O.lam_pos O.pos S.K

theorem tied : S.Tied (O.metric j) := by
  intro f x z hx
  exact (O.valid.directions j f).signs.zero_eta _ _ _ _ _
    ((O.valid.directions j f).dist.zero x z hx)

theorem direct (a : Bool) (x z : X) :
    ((O.lane j e a).net S.labels S.K).direct x z (pdist (O.metric j e) x z) := by
  let V (a : Bool) := (O.lane j e a).net S.labels S.K
  have he : pdist ((V false).direction (V true)) x z ≤ pdist (O.metric j e) x z := le_rfl
  have h := (Net.direction_le _ _).mp he
  cases a
  · exact h.1
  · exact h.2

theorem pricing :
    (∀ x z, ∃ p ∈ S.atlas.choices x z, pdist (C.profile j) x z =
      (S.parts x z p).cost (O.metric j)/b) ∧
    ∀ x z p, p ∈ S.atlas.choices x z →
      pdist (C.profile j) x z ≤ (S.parts x z p).cost (O.metric j)/b := by
  obtain ⟨V,hπ,_,hp,he⟩ := O.exactChain j
  have hc (x z p) (h : p ∈ S.atlas.choices x z) :
      V.normalized.chart.cost x z p = (S.parts x z p).cost (O.metric j)/b := by
    rw [V.norm_cost x z p h,hp,he]
    rfl
  constructor
  · intro x z
    obtain ⟨p,h,hh⟩ := hπ.attains x z
    exact ⟨p,h,hh.trans (hc x z p h)⟩
  · exact fun x z p h => (hπ.minimal x z p (mem_filter.mp h).2).trans_eq (hc x z p h)

end KiwiLean.R412.Adaptive.Sheet.Aligned
