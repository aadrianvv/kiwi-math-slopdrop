import KiwiLean.R404.QuadPrefixSquare
import KiwiLean.R404.QuadRunHeight
import KiwiLean.R404.QuadBand

/-! An unconditional joint pricing theorem inside the class
of actual segment tests. The tolerance on terminal lengths is
uniform over the integer width, and opposite sides may have
independent cutoffs. All tests use the same critical configuration. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical


namespace Banks.Exact.Prefix
open KiwiLean.R404.Triangular.QuadLimit

open KiwiLean.R404.Triangular.QuadLimit.Square

variable {k : ℕ} {δ : ℝ} {i : ℤ}

theorem High.near (a : High k δ i) (kp : 0 < k) (w : Bool) :
    Square.Near w δ (floorStart w) (floorStop w (slope k i)) := by
  have p := a.pos
  have q : (i:ℝ) ≤ k := by exact_mod_cast a.cap
  have v : (0:ℝ) < k := by exact_mod_cast kp
  exact floor_near w (x:=slope k i) (by unfold slope;positivity)
    ((lt_div_iff₀ v).mpr a.close) ((div_le_iff₀ v).mpr (by linarith))

theorem square_prices : ∃ δ > (0:ℝ), ∀ k : ℕ, 0 < k →
    band k δ ⊆ segments ∧ PositivePrices (band k δ) := by
  obtain ⟨d,dp,lim⟩ := Square.full
  refine ⟨d,dp,fun k kp => ⟨band_sub kp,?_⟩⟩
  intro F sub
  by_cases ne : F.Nonempty
  · have mem := band_common F sub ne
    apply (band_slow mem).sparse
    intro ε ep
    obtain ⟨i,j,a,b,eq⟩ := mem
    obtain ⟨p,h⟩ := lim (floor_height _ _) (floor_height _ _) (a.near kp true) (b.near kp false)
    have big : Tendsto (fun n => k*n) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n kp) tendsto_id
    refine ⟨2,fun n => mass (pairEvent k i j (k*n)),p,by decide,h.comp big,?_⟩
    exact Eventually.of_forall fun n => by rw [eq,even_price kp,sub_self,abs_zero];exact ep.le
  have eq (n) : common F n = univ := by ext;simp [common,Finset.not_nonempty_iff_eq_empty.mp ne]
  simp only [eq]
  exact ⟨_,tendsto_const_nhds⟩

theorem square_patterns : ∃ δ > (0:ℝ), ∀ k : ℕ, 0 < k →
    ∀ E : ℕ → Signal, (∀ i, E i ∈ band k δ) → ∀ n : ℕ, ∀ u : Tape,
    ∃ p, Tendsto (fun m => mass (answers E m ⁻¹' word n u)) atTop (𝓝 p) := by
  obtain ⟨d,dp,pay⟩ := square_prices
  refine ⟨d,dp,?_⟩
  intro k kp E mem n u
  have me (i m) : MeasurableSet (E i m) := by
    obtain ⟨a,b,_,_,e⟩ := mem i
    rw [e]
    exact path_ms ..
  have eq (m) : common ∅ m = univ := by ext;simp [common]
  simpa only [eq,univ_inter,mass] using
    signed_prices (pay k kp).2 mem me n u ∅ (by simp)

#print axioms square_prices
#print axioms square_patterns

end Banks.Exact.Prefix
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
