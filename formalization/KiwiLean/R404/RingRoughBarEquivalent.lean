import KiwiLean.R404.RingRoughBarApprox

/-! Full reduction of the original averaged crossing input.
Only common-length vertical probes need be tested. Their
centers may be required to have any fixed multiple of the
probe scale as clearance in every query. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical


namespace Banks.Exact.Bar

open Query
variable {R : ℕ}

def Approx {ι : Type} (F : ι → Query) :=
  ∀ ε : ℝ, 0 < ε → ∃ (K : ℕ) (g : ℕ → ℝ) (v : ℝ), 0 < K ∧ Tendsto g atTop (𝓝 v) ∧
    ∀ᶠ n in atTop, |mass (panel F (K*n))-g n| ≤ ε

theorem steady {ι : Type} (F : ι → Query)
    (test : ∀ f : Unit → ι, Function.Injective f → Approx (F ∘ f))
    (i : ι) : Steady (F i).vote := by
  let T := F i
  have sm := T.geometry.slow T.color
  have lim : ∃ v, Tendsto (fun n => mass (link T.D T.P T.Q T.color n)) atTop (𝓝 v) := by
    apply sm.sparse
    intro ε ep
    let f : Unit → ι := fun _ => i
    have inj : Function.Injective f := fun _ _ _ => Subsingleton.elim _ _
    obtain ⟨K,g,v,kp,t,ok⟩ := test f inj ε ep
    have eq : panel (F ∘ f) = signed (link T.D T.P T.Q T.color) T.color := by
      ext;simp [panel,f,T,Query.vote,event,link]
    rw [eq] at ok
    unfold signed at ok
    split at ok
    · exact ⟨K,g,v,kp,t,ok⟩
    refine ⟨K,_,_,kp,t.const_sub 1,?_⟩
    filter_upwards [ok] with n hn
    rw [link,mass_compl (path_ms ..)] at hn
    unfold link
    rw [abs_le] at hn ⊢
    constructor <;> linarith
  obtain ⟨_,lv⟩ := lim
  have ok := T.geometry.steady lv
  change Steady (signed (link T.D T.P T.Q T.color) T.color)
  unfold signed
  split
  · exact ok
  exact ok.neg

theorem VerticalAverages.generic (pay : VerticalAverages R) : GenericAverages := by
  intro ι _ F free
  have st := steady F (fun _ inj => pay.approx (free.restrict inj))
  obtain ⟨v,t⟩ := (panel_steady F st).slow.sparse (pay.approx free)
  exact ⟨v,t.cesaro.congr fun n => by rw [div_eq_inv_mul,total]⟩

theorem vertical_iff (R : ℕ) : VerticalAverages R ↔ AveragePrices := by
  refine ⟨fun h => generic_iff.mp h.generic,?_⟩
  intro h
  exact Frequently.of_forall fun _ F sub => h _ (fun E e => suite_sub (sub E e))

#print axioms vertical_iff

end Banks.Exact.Bar
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
