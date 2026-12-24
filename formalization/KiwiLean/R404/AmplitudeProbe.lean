import KiwiLean.R404.AmplitudeCore

/-! # Replacing a marked pivotal by an exterior filling test -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle.Amplitude
open Real MeasureTheory Set Filter KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Topology
open GPSLocal GPSLocal.Splice GPSPlane.Cutoff.Moment GPSPlane.Cutoff.Moment.Fill GPSMarks
open scoped Classical
variable {Q : Quad} {t s r b L : ℕ} {u w : Config}

def openedPivot (r : ℕ) (Q : Quad) := Fill.lift {0} r (pivotal Q.event 0)

theorem remote (r : ℕ) (Q : Quad) : Bridge.Outside {0} r (openedPivot r Q) :=
  lift_outside Q.domain.1 fun {_ _} eq => local_pivot Q fun _ hx => eq hx

theorem single_sep (d : ℕ) : Spaced {0} d := by
  intro i hi j hj ne
  exact False.elim (ne ((Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm))

theorem rooted (room : Space Q t) (tp : 2 ≤ t) (piv : u ∈ pivotal Q.event 0) : u ∈ hit {0} t := by
  intro i hi
  rw [Finset.mem_singleton.mp hi]
  exact room.pivot tp piv

theorem inward (room : Space Q t) (tp : 2 ≤ t) (good : Clean {0} r b s t w)
    (openP : w ∈ openedPivot r Q) : w ∈ pivotal Q.event 0 := by
  obtain ⟨u,piv,eq⟩ := openP
  obtain ⟨H,fix,_⟩ := good.step (Finset.mem_singleton_self 0) (Finset.Subset.refl _)
    eq (rooted room tp piv)
  have same : patch 0 r u w = w := funext fun _ => fix (by simp [exposed])
  rw [same] at H
  exact carry_pivot H good.st.le room piv

structure Representative (E : ℕ → Quad → Set Config) : Prop where
  outside : ∀ r Q, Bridge.Outside {0} r (E r Q)
  include_pivot : ∀ r Q, pivotal Q.event 0 ⊆ E r Q
  recover : ∀ {Q t r b s w}, Space Q t → 2 ≤ t → Clean {0} r b s t w →
    w ∈ E r Q → w ∈ pivotal Q.event 0

theorem opened_rep : Representative openedPivot :=
  ⟨remote,fun _ _ u h => ⟨u,h,fun {_} _ => rfl⟩,fun {_ _ _ _ _ _} => inward⟩

theorem Representative.error {E : ℕ → Quad → Set Config} (H : Representative E) {R δ : ℝ} (rp : 0 ≤ R) (size : 2*(R+2) ≤ L)
    (r1 : 1 ≤ r) (rb : r+1 < b) (bs : b+1 < s) (st : s < t)
    (near : 2*(s:ℝ) < R) (sl : s < L) (far : 2*R ≤ t) (dp : 0 ≤ δ)
    (left : (siteLaw half).real (unsafeBand r b) ≤ δ * Clock.weight (Clock.diskExit R))
    (right : (siteLaw half).real (unsafeBand b s) ≤ δ * Clock.weight (Clock.diskExit R))
    (room : Space Q t) :
    |Bridge.probe (exits R {0}) (E r Q) - price Q / Clock.weight (Clock.diskExit R)| ≤
      2 * δ := by
  have tp : 2 ≤ t := by omega
  have gap : ∀ i ∈ ({0} : Finset Site), ∀ j ∈ ({0} : Finset Site), i ≠ j →
      latticeDist i j + s < t ∨ t+s < latticeDist i j := by
    intro i hi j hj ne
    exact False.elim (ne ((Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm))
  have sub : pivotal Q.event 0 ⊆ exits R {0} := fun _ h => hit_exit far _ (rooted room tp h)
  have incl := H.include_pivot r Q
  have upper := Fill.error rp size (single_sep _) r1 rb bs st near sl dp left right gap
    (fun {_} h => H.recover room tp h)
  have weight := exits_price rp size _ (single_sep _)
  rw [Finset.card_singleton,pow_one] at weight
  rw [inter_eq_left.mpr sub,weight,Finset.card_singleton,Nat.cast_one,mul_one] at upper
  have lower : price Q / Clock.weight (Clock.diskExit R) ≤
      Bridge.probe (exits R {0}) (E r Q) := by
    rw [← weight]
    exact div_le_div_of_nonneg_right (measureReal_mono (subset_inter_iff.mpr ⟨sub,incl⟩))
      measureReal_nonneg
  rw [abs_of_nonneg (sub_nonneg.mpr lower),sub_le_iff_le_add,add_comm]
  exact upper

theorem probe_error {R δ : ℝ} (rp : 0 ≤ R) (size : 2*(R+2) ≤ L)
    (r1 : 1 ≤ r) (rb : r+1 < b) (bs : b+1 < s) (st : s < t)
    (near : 2*(s:ℝ) < R) (sl : s < L) (far : 2*R ≤ t) (dp : 0 ≤ δ)
    (left : (siteLaw half).real (unsafeBand r b) ≤ δ * Clock.weight (Clock.diskExit R))
    (right : (siteLaw half).real (unsafeBand b s) ≤ δ * Clock.weight (Clock.diskExit R))
    (room : Space Q t) :
    |Bridge.probe (exits R {0}) (openedPivot r Q) - price Q / Clock.weight (Clock.diskExit R)| ≤
      2 * δ := by
  exact opened_rep.error rp size r1 rb bs st near sl far dp left right room

#print axioms probe_error
end KiwiLean.R404.Triangular.PivotalAngle.Amplitude
