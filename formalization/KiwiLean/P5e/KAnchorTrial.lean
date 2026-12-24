import KiwiLean.P5e.KAnchorSplice
import KiwiLean.P5e.RestartDExit

namespace KiwiLean.P5e.KBonus
open MeasureTheory ProbabilityTheory Filter Set KiwiLean.P5d
open RestartD TubeD _root_.KiwiLean.P5e.Squash
open scoped NNReal ENNReal Topology

noncomputable section
set_option maxHeartbeats 1000000

variable {d : ℕ}

open Bonus Metric

variable {Q : Direction d} {p C₀ H M : ℝ} {μ : ℝ → Measure (Ambient d)}
    {C : Cone.Corridor Q.K Q.v p C₀ μ} {k : ℕ} {r : ℝ≥0} {x y : Path d}

abbrev Greedy (Q : Direction d) (p : ℝ) :=
  Renewals (standard d) (target (toEuclidean d) Q.v Q.K) p

abbrev process (Q : Direction d) := parts (exitTime Q)

abbrev clippedPay (Q : Direction d) (k : ℕ) (H : ℝ) :=
  normalized (world d) (process Q) (anchoredPay Q k) H

theorem greedy_pieces (hg : Greedy Q p) : Pieces (world d) (process Q) :=
  ⟨parts_meas hg.stop,hg.indep,hg.law⟩

theorem greedy_steps (hg : Greedy Q p) :
    ∀ᵐ x ∂world d, x 0 = 0 ∧ GoodSteps Q (exitTime Q) x :=
  (starts (standard d)).and (hg.visits.mono fun _ hx => hx.2)

theorem greedy_finite (hg : Greedy Q p) :
    ∀ᵐ x ∂world d, ∀ i, exitTime Q (reset Q x i) ≠ ∞ :=
  ae_all_iff.mpr fun i => ((fresh_preserves (wiener_spec (High.identityMatrix d))
    hg.stop hg.finite).iterate i).quasiMeasurePreserving.ae hg.finite

def TrialPair (Q : Direction d) (k : ℕ) (H a b : ℝ) : Prop :=
  ∃ U V : Set (Path d), Decided (exitTime Q) U ∧ Decided (exitTime Q) V ∧
    a/(k:ℝ) ≤ (world d).real U ∧ b/(k:ℝ) ≤ (world d).real V ∧
    ∀ y ∈ U, ∀ x ∈ V, Compatible Q H y x

theorem mark_test (hg : Greedy Q p) {A : Set (Path d)} (ha : Decided (exitTime Q) A) :
    ∃ S : Set (Stopped d), MeasurableSet S ∧
      (world d).real (process Q 0 ⁻¹' S) = (world d).real A ∧
      ∀ᵐ x ∂world d, ∀ i, process Q i x ∈ S → reset Q x i ∈ A := by
  obtain ⟨S,hs,he⟩ := mark_event hg.stop ha
  refine ⟨S,hs,measureReal_congr ?_,?_⟩
  · filter_upwards [hg.finite] with x hx
    exact propext (he x hx)
  filter_upwards [greedy_finite hg] with x hx
  exact fun i hi => (he _ (hx i)).mp hi

theorem anchored_step (hg : Greedy Q p) {a b D : ℝ}
    (hk : 0 < k) (ha : 0 < a) (hb : 0 < b)
    (ht : TrialPair Q k H a b) (hH : 0 < H) (hD : 3 ≤ D) (hD' : D ≤ 4) :
    (3*clippedPay Q k H + gain a b * (1-clippedPay Q k H))/D ≤
      clippedPay Q (3*k) (D*H) := by
  obtain ⟨U,V,hu,hv,hu',hv',hc⟩ := ht
  obtain ⟨S,hs,hs',hs''⟩ := mark_test hg hu
  obtain ⟨T,ht,ht',ht''⟩ := mark_test hg hv
  refine (greedy_pieces hg).normalized_step hk ha hb hs ht
    (hu'.trans_eq hs'.symm) (hv'.trans_eq ht'.symm)
    (anchoredPay_meas Q k) (anchoredPay_nonneg Q) (anchoredPay_meas Q (3*k)) hH hD hD'
    ((greedy_steps hg).mono fun _ hx => hx.2.three hx.1 k) ?_
  filter_upwards [greedy_steps hg,hs'',ht''] with x hx hsx htx
  rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩
  rw [process,reward_score Q _ hx.1,zero_add]
  exact hx.2.splice hx.1 (i := k+i.val) (j := 2*k+j.val) (by omega) (by omega)
    (hc _ (hsx _ hi) _ (htx _ hj))

#print axioms anchored_step

end
end KiwiLean.P5e.KBonus
