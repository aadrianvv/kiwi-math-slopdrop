import KiwiLean.R412.TerrainWhole

/-!
# R412: the half-interval bridge

If a point has the tag opposite its physical side, stop
the mesh at the mark and use the measured graph discrepancy
there. Otherwise follow the mesh to the point itself. This
puts the whole support, not only the two ports, in a single
component of the finite halo.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

variable {V E X Y C : Type*} [MetricSpace Y]

namespace Diagram

variable {H : Diagram V E} {O : Host Y E} {p : V → Y} {e f k : E} {A S : Finset E}
  {u v : V} {s t : ℝ} {a b : Y}

variable {G : SimpleGraph X} {F : Interpolation G Y} {D R : ℝ} {x y z : X}

namespace Terrain

variable (T : H.Terrain S C O F D R)

theorem at_start (hf : f ∉ S) (hx : x ∈ T.core e)
    (hu : T.tag x = T.sectors.tag (H.src f))
    (ht : t ∈ Set.Icc 0 (O.length f)) (hp : F.send x = O.atPos f t) :
    (T.tube e).Reachable (T.port (H.src f)) x := by
  have hd : 0 < D := by linarith [T.unit]
  have hc : T.port (H.src f) ∈ T.core e := by
    change T.sectors.atNode (T.tag _) e
    rw [T.peg,← hu]; exact hx
  obtain ⟨hl,hr,hm⟩ := T.seam f hf
  have h (r : ℝ) (hr' : r ∈ Set.Icc 0 (T.time f)) :
      ∃ y, dist (F.send y) (O.atPos f r) ≤ 2 ∧
        (y ∈ T.core e ∨ gd G y (T.mark f) ≤ D) := by
    obtain ⟨y,hy,h₁,_⟩ := T.fill hf (show r ∈ Set.Icc 0 (O.length f) from
      ⟨hr'.1,by linarith [hr'.2]⟩)
    refine ⟨y,hy,(h₁ hr'.2).imp_left ?_⟩
    intro he
    change T.sectors.atNode (T.tag y) e
    rw [he,← hu]; exact hx
  have go {x : X} {t : ℝ} := halo.mesh (x := x) (t := t) F _ (O.lip f) T.connected hd T.radius T.inverse hc (T.start f) h
  rcases le_or_gt t (T.time f) with h₁|h₁
  · have hh := go (t := t) (x := x) ⟨ht.1,h₁⟩ (show dist (F.send x) (O.atPos f t) ≤ 2 by
      rw [hp,dist_self]; norm_num) (.inl hx)
    exact halo.catches.end_close T.connected hd T.radius hh hx (.inl rfl)
  have he := ((T.orientation f hf x t ht hp).2 h₁).resolve_left
    (fun h => T.sectors.outside f hf (hu.symm.trans h))
  have hh := go (t := T.time f) (x := T.mark f) ⟨by linarith,le_rfl⟩
    (show dist (F.send (T.mark f)) (O.atPos f (T.time f)) ≤ 2 by rw [hm,dist_self]; norm_num)
    (.inr (by rw [gd_self]; exact hd.le))
  exact halo.catches.end_close T.connected hd T.radius hh hx (.inr ⟨rfl,he⟩)

theorem at_finish (hf : f ∉ S) (hx : x ∈ T.core e)
    (hu : T.tag x = T.sectors.tag (H.dst f))
    (ht : t ∈ Set.Icc 0 (O.length f)) (hp : F.send x = O.atPos f t) :
    (T.tube e).Reachable (T.port (H.dst f)) x := by
  have hd : 0 < D := by linarith [T.unit]
  have hc : T.port (H.dst f) ∈ T.core e := by
    change T.sectors.atNode (T.tag _) e
    rw [T.peg,← hu]; exact hx
  obtain ⟨hl,hr,hm⟩ := T.seam f hf
  let g (r : ℝ) := O.atPos f (O.length f - r)
  have hg : LipschitzWith 1 g := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro s t
    rw [NNReal.coe_one,one_mul,Real.dist_eq]
    exact (segment O f _ _).trans_eq (by rw [sub_sub_sub_cancel_left,abs_sub_comm])
  have hg₀ : F.send (T.port (H.dst f)) = g 0 := by rw [T.finish]; simp [g]
  have h (r : ℝ) (hr' : r ∈ Set.Icc 0 (O.length f - T.time f)) :
      ∃ y, dist (F.send y) (g r) ≤ 2 ∧ (y ∈ T.core e ∨ gd G y (T.mark f) ≤ D) := by
    have hh : T.time f ≤ O.length f - r := by linarith [hr'.2]
    obtain ⟨y,hy,_,h₁⟩ := T.fill hf (show O.length f - r ∈ Set.Icc 0 (O.length f) from
      ⟨by linarith,by linarith [hr'.1]⟩)
    refine ⟨y,hy,(h₁ hh).imp_left ?_⟩
    intro he
    change T.sectors.atNode (T.tag y) e
    rw [he,← hu]; exact hx
  have go {x : X} {t : ℝ} := halo.mesh (x := x) (t := t) F g hg T.connected hd T.radius T.inverse hc hg₀ h
  rcases le_or_gt (T.time f) t with h₁|h₁
  · have hh := go (t := O.length f - t)
      ⟨sub_nonneg.mpr ht.2,sub_le_sub_left h₁ _⟩
      (show dist (F.send x) (g (O.length f - t)) ≤ 2 by
        unfold g; rw [sub_sub_cancel,hp,dist_self]; norm_num) (.inl hx)
    exact halo.catches.end_close T.connected hd T.radius hh hx (.inl rfl)
  have he := ((T.orientation f hf x t ht hp).1 h₁).resolve_left
    (fun h => T.sectors.outside f hf (h.symm.trans hu))
  have hh := go (t := O.length f-T.time f) (x := T.mark f) ⟨by linarith,le_rfl⟩
    (show dist (F.send (T.mark f)) (g (O.length f-T.time f)) ≤ 2 by
      unfold g; rw [sub_sub_cancel,hm,dist_self]; norm_num)
    (.inr (by rw [gd_self]; exact hd.le))
  exact halo.catches.end_close T.connected hd T.radius hh hx (.inr ⟨rfl,he⟩)

theorem reaches (hx : x ∈ T.core e) :
    (T.tube e).Reachable (T.port (H.src e)) x := by
  obtain ⟨f,t,ht,hp⟩ := O.cover (F.send x)
  have hf := T.position x f t ht hp
  have hw : T.sectors.atNode (T.tag x) e := hx
  by_cases hs : f ∈ S
  · have hn := (T.sectors.short_ends hf hs).1
    rw [← hn] at hw
    exact (T.from_port hw).trans (T.reach_whole (fun _ h => T.short_all hs hw h) ht hp)
  rcases hf with h|h
  · rw [← h] at hw
    exact (T.from_port hw).trans (T.at_start hs hx h.symm ht hp)
  rw [← h] at hw
  exact (T.from_port hw).trans (T.at_finish hs hx h.symm ht hp)

end Terrain
end Diagram
end KiwiLean.R412.Routing
