import KiwiLean.R404.RingRoughBankShell

/-! For the ranked snapshot all queried bits can be taken increasing.
They use a finite union of axial rectangles as the deterministic
path domain and a single literal axial rectangle at each terminal. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
def probes {S : Finset Index} {k : ℕ} (e γ δ a : ℝ) (T : S → PixelTest)
    (B : Finset Site) (y : Tuple k) (L : Fin k → PortalCutoff) (M : Fin k → ℕ) : Set Probe :=
  (⋃ j, portals (fun n => points γ n y j) (L j)) ∪
  (⋃ i, raster γ δ B y (T i) '' {p | rootQuery (rasterInc γ B y (T i)) p.1 p.2}) ∪
  (⋃ j, ⋃ m, ⋃ _ : M j ≤ m, ⋃ idx, shell e γ δ a y j m idx '' {p | p.1 ≠ p.2})

theorem tuple {S : Finset Index} {k : ℕ} {e γ δ a : ℝ} {T : S → PixelTest}
    {B : Finset Site} {y : Tuple k} {L : Fin k → PortalCutoff} {M : Fin k → ℕ}
    (prices : PositivePrices (tests (probes e γ δ a T B y L M))) :
    PositivePrices (tupleSignals e γ δ a T B y L M) := by
  apply from_tests prices
  simp only [tupleSignals,probes,Set.mem_union,mem_iUnion,mem_range,mem_image,mem_ofPred_eq]
  rintro E ((⟨j,h⟩|⟨i,p,rfl⟩)|⟨j,m,high,idx,p,rfl⟩)
  · obtain ⟨H,hh,eq⟩ := read_portals _ _ h
    exact .inl ⟨H,.inl (.inl ⟨j,hh⟩),eq⟩
  · by_cases ok : rootQuery (rasterInc γ B y (T i)) p.1 p.2
    · exact .inl ⟨_,.inl (.inr ⟨i,p,ok,rfl⟩),raster_exact _ _ _ _ _ _ ok⟩
    right; ext; simp [rasterSignal,paintSignal,ok]
  by_cases ok : p.1 ≠ p.2
  · exact .inl ⟨_,.inr ⟨j,m,high,idx,p,ok,rfl⟩,shell_exact _ _ _ _ _ _ _ _ _ ok⟩
  right; ext; simp [shellSignal,bareGate,not_not.mp ok]

end Banks
open Banks

def TupleRectanglePrices (e : ℝ) : Prop :=
  ∀ Z : Set ℝ, Z.Countable → ∀ S : Finset Index,
    ∃ᶠ γ in 𝓝[>] (0:ℝ), γ ∉ Z ∧ ∀ (B : Finset Site) (k : ℕ),
      ∀ (t u : ℚ) (tp : 0 < t) (tu : t < u) (u1 : u < 1), ∀ᵐ y : Tuple k, Function.Injective y →
        ∃ a : ℝ, 0 < a ∧ 3*a ≤ e ∧ (Pairwise fun i j => 7*a < γ*dist (y i) (y j)) ∧
          ∃ᶠ δ in 𝓝[>] (0:ℝ), ∃ L M, PositivePrices
            (tests (probes e γ δ a (chosenRaster S t u tp tu u1) B y L M))

theorem TupleRectanglePrices.paths {e : ℝ} (prices : TupleRectanglePrices e) :
    TuplePathPrices e := by
  intro Z ct S
  refine (prices Z ct S).mono ?_
  rintro γ ⟨out,h⟩
  refine ⟨out,?_⟩
  intro B k t u tp tu u1
  filter_upwards [h B k t u tp tu u1] with y observe
  intro inj
  obtain ⟨a,ap,ae,away,pay⟩ := observe inj
  refine ⟨a,ap,ae,away,pay.mono ?_⟩
  rintro δ ⟨L,M,price⟩
  exact ⟨L,M,Banks.tuple price⟩

theorem snapshot_of_rectangle_prices (charts : DomainCharts) (read : AngularRectanglePrices)
    (paths : ∃ᶠ e in 𝓝[>] (0:ℝ), TupleRectanglePrices e) :
    ∃ v, Tendsto (nearState (-1)) atTop (𝓝 v) :=
  snapshot_of_integer_paths charts read.paths (paths.mono fun _ price => price.paths)

#print axioms Banks.tuple
#print axioms snapshot_of_rectangle_prices
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
