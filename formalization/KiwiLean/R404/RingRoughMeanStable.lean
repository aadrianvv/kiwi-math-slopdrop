import KiwiLean.R404.RingRoughMeanMarginal

/-! For one segment query, ordinary marginal convergence upgrades
the one-sided translated estimates to two-sided control on the
same field with no translation. This permits combining arbitrary
overlapping observation windows. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
namespace Exact
def Steady (E : Signal) :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ n : ℕ, K ≤ n → ∀ t : ℕ, t*K ≤ n →
    mass (errors (E n) (E (n+t))) ≤ ε

theorem error_trans (A B C : Set Config) :
    mass (errors A B) ≤ mass (errors A C) + mass (errors B C) := by
  have sub : errors A B ⊆ errors A C ∪ errors B C := by unfold errors;tauto_set
  exact (measureReal_mono sub).trans (measureReal_union_le ..)

theorem error_price {A C : Set Config} (a : MeasurableSet A) (c : MeasurableSet C)
    {ε v : ℝ} (low : v-ε < mass A) (high : mass C < v+ε)
    (miss : mass (A \ C) ≤ ε) : mass (errors A C) ≤ 4*ε := by
  have one := measureReal_sdiff_add_inter (μ:=siteLaw critical) (s:=A) c
  have two := measureReal_sdiff_add_inter (μ:=siteLaw critical) (s:=C) a
  rw [inter_comm C] at two
  unfold mass at *
  apply (measureReal_union_le ..).trans
  linarith

variable {P Q D : Rect} {b : Bool}

theorem Geometry.steady (h : Geometry D P Q)
    {v : ℝ} (lim : Tendsto (fun n => mass (link D P Q b n)) atTop (𝓝 v)) :
    Steady (link D P Q b) := by
  intro ε ep
  have pos : 0 < ε/8 := by positivity
  obtain ⟨a,_,z,fit⟩ := fits h.size
  obtain ⟨A,u⟩ := h.compare b (fit 0 (by omega)) pos
  obtain ⟨B,w⟩ := h.compare b (fit 1 le_rfl) pos
  obtain ⟨N,ok⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp lim _ pos)
  refine ⟨A+B+N,?_⟩
  intro n hn t ht
  let E := link D P Q b
  let C := shiftConfig (-dilate t z) ⁻¹' E (n+a*t)
  have me (i) : MeasurableSet (E i) := path_ms ..
  have mc : MeasurableSet C :=
    (measurePreserving_shiftConfig critical _).measurable (me _)
  have near (i) (big : N ≤ i) : v-ε/8 < mass (E i) ∧ mass (E i) < v+ε/8 := by
    have low := ok i big
    rw [Real.dist_eq,abs_lt] at low
    change -(ε/8) < mass (E i)-v ∧ mass (E i)-v < ε/8 at low
    constructor <;> linarith only [low]
  have high : mass C < v+ε/8 := by
    have eq : mass C = mass (E (n+a*t)) :=
      (measurePreserving_shiftConfig critical _).measureReal_preimage (me _).nullMeasurableSet
    exact eq.trans_lt (near _ (by omega)).2
  have first := u n (by omega) t ((Nat.mul_le_mul_left t (by omega : A ≤ A+B+N)).trans ht)
  have last := w n (by omega) t ((Nat.mul_le_mul_left t (by omega : B ≤ A+B+N)).trans ht)
  simp only [zero_mul,one_mul,add_zero] at first last
  apply (error_trans _ _ C).trans
  have p := error_price (me n) mc (near n (by omega)).1 high first
  have q := error_price (me (n+t)) mc (near (n+t) (by omega)).1 high last
  change mass (errors (E n) C) + mass (errors (E (n+t)) C) ≤ ε
  linarith only [p,q]

#print axioms Geometry.steady
end Exact
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
