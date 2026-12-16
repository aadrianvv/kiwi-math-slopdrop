import KiwiLean.R412.MarkerGeometry
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# R412 §2: reading the sign of a seam from two source distances

The test uses only the unweighted source graph. The proof uses real
positions on a single open edge in a neighborhood of the marked sample.
A shortest walk with endpoints on opposite sides of a position must
come within one of it. The inverse bound turns this into a detour of at
most twice D in the source.
-/

set_option autoImplicit false
noncomputable section

namespace KiwiLean.R412.Markers

variable {X : Type*} {G : SimpleGraph X} {D : ℝ} {a x y z : X}

/-- Real-valued distance on the unweighted source graph. -/
def gd (G : SimpleGraph X) (x y : X) : ℝ := G.dist x y

theorem gd_sym (G : SimpleGraph X) (x y : X) : gd G x y = gd G y x := by
  unfold gd
  rw [SimpleGraph.dist_comm]

theorem gd_tri (h : G.Connected) (x y z : X) :
    gd G x z ≤ gd G x y + gd G y z := by
  unfold gd
  exact_mod_cast h.dist_triangle (u := x) (v := y) (w := z)

@[simp] theorem gd_self (G : SimpleGraph X) (x : X) : gd G x x = 0 := by
  simp [gd]

theorem gd_adj (h : G.Adj x y) : gd G x y = 1 := by
  simp [gd,SimpleGraph.dist_eq_one_iff_adj.mpr h]

@[instance_reducible] def graphMetric (h : G.Connected) : PseudoMetricSpace X where
  dist := gd G
  dist_self := gd_self G
  dist_comm := gd_sym G
  dist_triangle := gd_tri h

theorem support_dist (p : G.Walk x y) (hu : z ∈ p.support) :
    gd G x z + gd G z y ≤ p.length := by
  classical
  have ht := Nat.add_le_add (SimpleGraph.dist_le (p.takeUntil z hu))
    (SimpleGraph.dist_le (p.dropUntil z hu))
  rw [← SimpleGraph.Walk.length_append,p.take_spec hu] at ht
  unfold gd
  exact_mod_cast ht

theorem walk_passes (t : X → ℝ) (p : G.Walk x y)
    (hx : t x ≤ t z) (hy : t z ≤ t y)
    (hs : ∀ u ∈ p.support, ∀ v ∈ p.support, G.Adj u v → |t u-t v| ≤ 1) :
    ∃ u ∈ p.support, |t u - t z| ≤ 1 := by
  induction p with
  | @nil w =>
    exact ⟨w,by simp,by rw [le_antisymm hx hy]; simp⟩
  | @cons u v w huv q ih =>
    rw [SimpleGraph.Walk.support_cons] at hs ⊢
    by_cases h : t z ≤ t v
    · have hstep := hs u (by simp) v (List.mem_cons_of_mem u q.start_mem_support) huv
      exact ⟨u,by simp,abs_le.mpr ⟨by linarith [(abs_le.mp hstep).1],by linarith⟩⟩
    obtain ⟨b,hb,hb'⟩ := ih (le_of_not_ge h) hy
      (fun r hr s hs' => hs r (List.mem_cons_of_mem _ hr) s (List.mem_cons_of_mem _ hs'))
    exact ⟨b,List.mem_cons_of_mem _ hb,hb'⟩

/-- All samples within 2000D lie on one open edge. On this patch we
only use the upper bound on graph edges and the inverse bound at unit scale. -/
structure Patch (G : SimpleGraph X) (D : ℝ) (a : X) where
  t : X → ℝ
  step : ∀ u v, gd G a u ≤ 2000*D → gd G a v ≤ 2000*D → G.Adj u v → |t u-t v| ≤ 1
  inverse : ∀ u v, gd G a u ≤ 2000*D → gd G a v ≤ 2000*D → |t u-t v| ≤ 1 → gd G u v ≤ D

namespace Patch

variable (P : Patch G D a)

theorem detour (h : G.Connected) (hD : 0 < D) (hx : gd G a x ≤ 100*D)
    (hy : gd G a y ≤ 1010*D) (hz : gd G a z ≤ 1010*D)
    (ht : P.t x ≤ P.t z) (ht' : P.t z ≤ P.t y) :
    gd G x z + gd G z y ≤ gd G x y + 2*D := by
  obtain ⟨p,hp⟩ := h.exists_walk_length_eq_dist x y
  have hlen : (p.length : ℝ) = gd G x y := by rw [hp]; rfl
  have hn (u : X) (hu : u ∈ p.support) : gd G a u ≤ 2000*D := by
    have hu' : 0 ≤ gd G u y := by unfold gd; positivity
    have hh := gd_tri h x a y
    rw [gd_sym G x a] at hh
    linarith [support_dist p hu,gd_tri h a x u]
  obtain ⟨u,hu,hu'⟩ := walk_passes P.t p ht ht'
    (fun r hr s hs => P.step r s (hn _ hr) (hn _ hs))
  have hi := P.inverse u z (hn _ hu) (by linarith) hu'
  linarith [gd_tri h x u z,gd_tri h z u y,gd_sym G z u,support_dist p hu]

/-- Outside the 10D uncertainty ball the distance test detects the actual side. -/
theorem detect (h : G.Connected) (hD : 0 < D) (hx : gd G a x ≤ 100*D)
    (hfar : 10*D < gd G a x) {b : X} (hb : 1000*D ≤ gd G a b)
    (hb' : gd G a b ≤ 1010*D) (hside : P.t a < P.t b) :
    G.dist x b < G.dist a b ↔ P.t a < P.t x := by
  have ha := gd_self G a
  have hs := gd_sym G x a
  constructor
  · intro hm
    have hm' : gd G x b < gd G a b := by unfold gd; exact_mod_cast hm
    by_contra! hneg
    linarith [P.detour h hD hx hb' (by linarith) hneg hside.le]
  · intro hpos
    have hxb : P.t x ≤ P.t b := by
      by_contra! hneg
      have h₀ : 0 ≤ gd G b x := by unfold gd; positivity
      linarith [P.detour h hD (by linarith) (by linarith) hb' hside.le hneg.le]
    have hm : gd G x b < gd G a b := by
      linarith [P.detour h hD (by linarith) hb' (by linarith) hpos.le hxb]
    unfold gd at hm
    exact_mod_cast hm

end Patch
end KiwiLean.R412.Markers
