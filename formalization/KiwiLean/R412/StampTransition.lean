import KiwiLean.R412.TileStamp

/-!
# R412: the only target-colour changes occur at a marked tile

If the one-unit interpolation moves between different intervals,
it lands near tips of the same short component. If its colours
differ, it must therefore follow a single interval within two
of an actual mark. Propagate agreement between the computed
graph labels and the target stamp from an auxiliary point,
checking agreement only near the marks.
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

namespace Stamps

variable (T : H.Stamps S C O F)

theorem change (hxy : G.Adj x y) (hne : T.stamp (F.send x) ≠ T.stamp (F.send y)) :
    ∃ e ∉ S, dist (F.send y) (F.send (T.mark e)) ≤ 2 := by
  obtain ⟨e,s,hs,hx⟩ := O.cover (F.send x)
  obtain ⟨f,t,ht,hy⟩ := O.cover (F.send y)
  rw [hx,hy,T.stamp_at hs,T.stamp_at ht] at hne
  have hh := F.edge hxy
  rw [hx,hy] at hh
  have hL (k : E) (hk : k ∉ S) : 2 ≤ O.length k :=
    by linarith [(T.seam k hk).1,(T.seam k hk).2.1]
  rcases T.intrinsic.nearby hs ht (hh.trans_lt (by norm_num : (1:ℝ) < 2)) hL with
    ⟨rfl,hst⟩|⟨u,v,b,c,hu,hv,hl,hr⟩
  · have he : e ∉ S := fun he => hne ((T.side_short he _).trans (T.side_short he _).symm)
    refine ⟨e,he,?_⟩
    rw [hy,← (T.seam e he).2.2]
    refine (lipschitzWith_iff_dist_le_mul.mp (O.lip e) _ _).trans ?_
    rw [NNReal.coe_one,one_mul,Real.dist_eq]
    obtain ⟨h₁,h₂⟩ := abs_le.mp hst
    unfold side at hne
    split at hne <;> split at hne
    · exact (hne rfl).elim
    · exact abs_le.mpr ⟨by linarith,by linarith⟩
    · exact abs_le.mpr ⟨by linarith,by linarith⟩
    exact (hne rfl).elim
  have h₁ := T.near_tip hs hu (by linarith [abs_nonneg (t-c)])
  have h₂ := T.near_tip ht hv (by linarith [abs_nonneg (s-b)])
  exact (hne (h₁.trans (((T.sectors.fibre u v).mpr hl).trans h₂.symm))).elim

variable (tag : X → C) (hc : G.Connected) (lead : X)
  (base : tag lead = T.stamp (F.send lead))
  (hcorr : ∀ x e, e ∉ S → gd G x (T.mark e) ≤ D+1 → R < gd G x (T.mark e) →
    tag x = T.stamp (F.send x))
  (hinv : ∀ x y, dist (F.send x) (F.send y) ≤ 5 → gd G x y ≤ D)
  (htie : ∀ x y, G.Adj x y → tag x ≠ tag y → ∃ e ∉ S, gd G y (T.mark e) ≤ D)
  (hR : R ≤ D)

include hc base hcorr hinv htie hR in
theorem agreement (y : X) (hy : ∀ e ∉ S, R < gd G y (T.mark e)) :
    tag y = T.stamp (F.send y) := by
  let P (x : X) := (∀ e ∉ S, R < gd G x (T.mark e)) → tag x = T.stamp (F.send x)
  have step {x y : X} (h : G.Adj x y) (hx : P x) : P y := by
    intro hv
    by_cases hn : ∀ e ∉ S, D+1 < gd G y (T.mark e)
    · have h₁ : tag x = tag y := by
        by_contra ht
        obtain ⟨e,he,hh⟩ := htie x y h ht
        linarith [hn e he]
      have h₂ : T.stamp (F.send x) = T.stamp (F.send y) := by
        by_contra ht
        obtain ⟨e,he,hh⟩ := T.change h ht
        linarith [hn e he,hinv _ _ (hh.trans (by norm_num : (2:ℝ) ≤ 5))]
      refine h₁.symm.trans ((hx ?_).trans h₂)
      intro e he
      linarith [hn e he,gd_tri hc y x (T.mark e),gd_adj h.symm]
    push Not at hn
    obtain ⟨e,he,hh⟩ := hn
    exact hcorr y e he hh (hv _ he)
  have run (a b : X) (w : G.Walk a b) (ha : P a) : P b := by
    induction w with
    | nil => exact ha
    | cons h _ ih => exact ih (step h ha)
  obtain ⟨w⟩ := hc lead y
  exact run _ _ w (fun _ => base) hy

end Stamps
end Diagram
end KiwiLean.R412.Routing
