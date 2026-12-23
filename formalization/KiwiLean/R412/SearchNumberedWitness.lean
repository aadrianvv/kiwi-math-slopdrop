import KiwiLean.R412.TransportBound

/-! The geometric witness fills the *printed* matrix at any bijective column
numbering. The order can be a function of the input list, not a classical
equivalence chosen using the hidden instance. No LP answer or dual vector is
assumed invariant under permutations. -/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Adaptive.Sheet.Transport
open Threshold

variable {X I B L E Y : Type*} {N : ℕ} {S : Sheet X I B L E N} [MetricSpace Y]
  {F : Interpolation S.graph Y} {T : Host Y E} [Fintype X] [Fintype E]
  {b : ℝ} (U : S.Transport F T) (H : S.Data F b)

include U H

theorem printed_witness [MeasurableSpace Y] [BorelSpace Y] {m : ℕ} (J : S.Columns ≃ Fin m) :
    ∃ w : Fin m → ℝ,
      (S.coor J.toEmbedding).Witness w (fun j => (S.scale j:ℝ)) F.send N ∧
      ∀ i, evaluate ((S.matrix J.toEmbedding).row i) w ≤ (S.matrix J.toEmbedding).rhs i := by
  let v : Fin m → ℝ := U.array ∘ J.symm
  obtain ⟨w,hw,hc,hm,_⟩ := F.host_pack T H.count H.hb H.hk S.uniform H.window H.scales
    H.decreasing H.anchor H.connected H.large (S.base J.toEmbedding) v (fun _ => U.bounded H _)
  have hh (j : Fin (N+1)) (e : E) (i : RulerIndex X I (S.steps e)) :
      w (S.axes J.toEmbedding j e i) =
        Ruler.values (S.labels.onSupport (S.support e)) (U.directional j e) (U.scalar j e) i := by
    have hu : S.axes J.toEmbedding j e i ∉ Set.range (S.base J.toEmbedding) := by
      rintro ⟨p,hp⟩
      have ha : (Sum.inl p : S.Columns) = .inr (j,⟨e,i⟩) := J.toEmbedding.injective hp
      contradiction
    rw [hw _ hu]
    change U.array (J.symm (J (.inr (j,⟨e,i⟩)))) = _
    rw [J.symm_apply_apply]
    rfl
  refine ⟨w,hc,((S.tests J.toEmbedding).real_matrix _).mp ?_⟩
  rw [tests,Tests.holds_merge,Tests.holds_each]
  refine ⟨hm,fun j => ?_⟩
  rw [Tests.holds_merge]
  constructor
  · rintro ⟨e,i⟩
    exact (U.legal H j e).fill (S.support_uniform e) (hw := hh j e) i
  · rw [linkTests,Tests.holds_links]
    have hσ : (fun x y => w ((S.coor J.toEmbedding).base j x y)) = F.sigma (S.scale j) :=
      funext fun _ => funext fun _ => hc.base_eq j (Nat.le_of_lt_succ j.isLt) _ _
    have hd : (fun e x y => w (Ruler.dis (S.axes J.toEmbedding j e) x y)) = U.directional j :=
      funext fun _ => funext fun _ => funext fun _ => hh j _ (.inl (_,_))
    rw [hσ,hd]
    exact U.links H j

#print axioms printed_witness
end KiwiLean.R412.Adaptive.Sheet.Transport
