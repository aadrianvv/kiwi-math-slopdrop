import KiwiLean.R412.SeamSign

/-!
# R412 §2: the graph tag consistency test

The observable data are pairs of samples and the two incident cluster
labels at each seam. Real positions are used only to prove that a
passing labeling exists and agrees with the geometric one outside the
small uncertainty regions. A passing labeling on a connected graph is
determined by a single vertex, and if any edge is flagged it is unique.
-/

set_option autoImplicit false
noncomputable section

namespace KiwiLean.R412.Markers

variable {X E B : Type*} {G : SimpleGraph X} {D : ℝ} {x y : X}

structure Measurements (X E B : Type*) where
  mark : E → X
  probe : E → X
  sides : E → Bool → B

namespace Measurements

variable (M : Measurements X E B)

def sign (G : SimpleGraph X) (e : E) (x : X) : Bool :=
  decide (G.dist x (M.probe e) < G.dist (M.mark e) (M.probe e))

def collar (G : SimpleGraph X) (D : ℝ) (e : E) (x : X) : Prop :=
  gd G (M.mark e) x ≤ 100*D

def flag (G : SimpleGraph X) (D : ℝ) (e : E) (x y : X) : Prop :=
  M.collar G D e x ∧ M.collar G D e y ∧ M.sign G e x ≠ M.sign G e y

def Passes (G : SimpleGraph X) (D : ℝ) (tag : X → B) : Prop :=
  ∀ x y, G.Adj x y →
    ((¬∃ e, M.flag G D e x y) → tag x = tag y) ∧
    ∀ e, M.flag G D e x y →
      tag x = M.sides e (M.sign G e x) ∧ tag y = M.sides e (M.sign G e y)

theorem propagate {p q : X → B} (hp : M.Passes G D p) (hq : M.Passes G D q)
    (w : G.Walk x y) (hx : p x = q x) : p y = q y := by
  induction w with
  | nil => exact hx
  | @cons u v z huv _ ih =>
    apply ih
    obtain ⟨hp₀,hp₁⟩ := hp u v huv
    obtain ⟨hq₀,hq₁⟩ := hq u v huv
    by_cases h : ∃ e, M.flag G D e u v
    · obtain ⟨e,he⟩ := h
      exact (hp₁ e he).2.trans (hq₁ e he).2.symm
    exact (hp₀ h).symm.trans (hx.trans (hq₀ h))

theorem determined (h : G.Connected) {p q : X → B} (hp : M.Passes G D p)
    (hq : M.Passes G D q) (hx : p x = q x) : p = q := by
  funext y
  obtain ⟨w⟩ := h x y
  exact M.propagate hp hq w hx

theorem unique_if_flagged (h : G.Connected) {p q : X → B} (hp : M.Passes G D p)
    (hq : M.Passes G D q) (hxy : G.Adj x y) (e : E) (he : M.flag G D e x y) :
    p = q :=
  M.determined h hp hq (((hp _ _ hxy).2 e he).1.trans ((hq _ _ hxy).2 e he).1.symm)

theorem constant_if_unflagged (h : G.Connected) {p : X → B} (hp : M.Passes G D p)
    (hf : ∀ x y, G.Adj x y → ¬∃ e, M.flag G D e x y) : p x = p y := by
  obtain ⟨w⟩ := h x y
  induction w with
  | nil => rfl
  | cons huv _ ih => exact ((hp _ _ huv).1 (hf _ _ huv)).trans ih

/-- At most one label choice per possible seed. No independent vertex guesses. -/
theorem card_passes [Fintype X] [Fintype B] [DecidableEq X] (h : G.Connected) (D : ℝ)
    [DecidablePred (M.Passes G D)] :
    Fintype.card {p : X → B // M.Passes G D p} ≤ Fintype.card B := by
  obtain ⟨x⟩ := h.nonempty
  exact Fintype.card_le_of_injective (fun p => p.val x) (fun p q hpq =>
    Subtype.ext (M.determined h p.property q.property hpq))

/-- The non-observable data needed for completeness. The last condition
only requires that an actual change of tag is local to some collar. -/
structure Witness (G : SimpleGraph X) (D : ℝ) (raw : X → B) where
  patch : ∀ e, Patch G D (M.mark e)
  apart : ∀ e f, e ≠ f → 200*D < gd G (M.mark e) (M.mark f)
  probeLo : ∀ e, 1000*D ≤ gd G (M.mark e) (M.probe e)
  probeHi : ∀ e, gd G (M.mark e) (M.probe e) ≤ 1010*D
  probePos : ∀ e, (patch e).t (M.mark e) < (patch e).t (M.probe e)
  rawSide : ∀ e x, M.collar G D e x →
    raw x = M.sides e (decide ((patch e).t (M.mark e) < (patch e).t x))
  crossing : ∀ x y, G.Adj x y → raw x ≠ raw y →
    ∃ e, M.collar G D e x ∧ M.collar G D e y

namespace Witness

variable {M} {raw : X → B} (W : M.Witness G D raw)

include W

theorem same_seam (h : G.Connected) {e f : E}
    (he : M.collar G D e x) (hf : M.collar G D f x) : e = f := by
  by_contra hne
  unfold collar at he hf
  linarith [W.apart e f hne,gd_tri h (M.mark e) x (M.mark f), gd_sym G x (M.mark f)]

theorem agrees (h : G.Connected) (hD : 0 < D) {e : E}
    (he : M.collar G D e x) (hx : 10*D < gd G (M.mark e) x) :
    raw x = M.sides e (M.sign G e x) := by
  have hh := (W.patch e).detect h hD he hx (W.probeLo e) (W.probeHi e) (W.probePos e)
  rw [W.rawSide e x he,sign]
  simp only [← hh]

/-- Every geometric witness yields a passing assignment, changing only
tags in the 10D balls and therefore preserving auxiliary tags away from them. -/
theorem recover (h : G.Connected) (hD : 1 ≤ D) :
    ∃ tag, M.Passes G D tag ∧ (∀ x, (∀ e, 10*D < gd G (M.mark e) x) → tag x = raw x) ∧
      ∀ e x, M.collar G D e x → tag x = M.sides e (M.sign G e x) := by
  classical
  let tag (x : X) := if hx : ∃ e, M.collar G D e x then
      M.sides hx.choose (M.sign G hx.choose x) else raw x
  have htag (e : E) (x : X) (he : M.collar G D e x) :
      tag x = M.sides e (M.sign G e x) := by
    have hex : ∃ f, M.collar G D f x := ⟨e,he⟩
    unfold tag
    rw [dite_eq_left hex,W.same_seam h hex.choose_spec he]
  have hraw (x : X) (hx : ∀ e, 10*D < gd G (M.mark e) x) : tag x = raw x := by
    by_cases he : ∃ e, M.collar G D e x
    · obtain ⟨e,he⟩ := he
      exact (htag _ _ he).trans (W.agrees h (by linarith) he (hx e)).symm
    simp [tag,he]
  refine ⟨tag,?_,hraw,htag⟩
  intro u v huv
  refine ⟨?_,fun e he => ⟨htag _ _ he.1,htag _ _ he.2.1⟩⟩
  intro hf
  by_cases hc : ∃ e, M.collar G D e u ∧ M.collar G D e v
  · obtain ⟨e,hu,hv⟩ := hc
    have hs : M.sign G e u = M.sign G e v :=
      Classical.byContradiction fun hn => hf ⟨e,hu,hv,hn⟩
    rw [htag _ _ hu,htag _ _ hv,hs]
  have hu (e : E) : 10*D < gd G (M.mark e) u := by
    by_contra! hle
    exact hc ⟨e,by unfold collar; linarith, by
      unfold collar; linarith [gd_tri h (M.mark e) u v,gd_adj huv]⟩
  have hv (e : E) : 10*D < gd G (M.mark e) v := by
    by_contra! hle
    exact hc ⟨e,by
      unfold collar; linarith [gd_tri h (M.mark e) v u,gd_adj huv.symm],
      by unfold collar; linarith⟩
  rw [hraw u hu,hraw v hv]
  exact Classical.byContradiction fun hne => hc (W.crossing u v huv hne)

end Witness
end Measurements
end KiwiLean.R412.Markers
