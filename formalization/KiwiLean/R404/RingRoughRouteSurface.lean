import KiwiLean.R404.RingRoughRouteNest

/-! Interleaving arbitrary real mesh sizes gives a single upper
surface of ranked masses. At regular radii the same surface supplies
lower bounds, with no need to identify a continuum annulus event. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Rim
open Set Filter MeasureTheory Clock Corridor Seam.Arms
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom
open scoped Topology Classical

def RoadPrices : Prop :=
  ∀ i j u v ε : ℝ, 0 < i → i < j → 4*j < v → v < u → 0 < ε →
    ∃ B : ℝ, ∀ N M : ℝ, B ≤ N → B ≤ M → radialMass u i N ≤ radialMass v j M + ε

theorem comparison_prices {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (read : ∀ R : ℕ → ℝ, (∀ n, 0 < R n) → Tendsto R atTop atTop →
      ∃ G : ℕ → Ω → Config, (∀ n, MeasurePreserving (G n) μ (siteLaw critical)) ∧
        RadialComparison μ G R (fun _ => 0)) : RoadPrices := by
  intro i j u v ε ip ij wide vu ep
  by_contra! h
  choose A B lo hi bad using fun n : ℕ => h ((n:ℝ)+1)
  let R := fun n : ℕ => if n%2=0 then A (n/2) else B (n/2)
  have low (n : ℕ) : (↑(n/2:ℕ):ℝ)+1 ≤ R n := by
    unfold R; split <;> first | exact lo _ | exact hi _
  have half : Tendsto (fun n : ℕ => n/2) atTop atTop := by
    apply tendsto_atTop.mpr
    intro m
    filter_upwards [eventually_ge_atTop (2*m)] with n big
    exact (by omega : m ≤ n/2)
  have inf : Tendsto R atTop atTop := tendsto_atTop_mono low
    (tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp half))
  obtain ⟨G,law,paths⟩ := read R (fun n => lt_of_lt_of_le (by positivity) (low n)) inf
  obtain ⟨⟨a,b⟩,ok⟩ := eventually_atTop.mp (paths.nested_prices law ip ij wide vu ep)
  let n := a+b
  have cmp := ok (2*n,2*n+1) (show a ≤ 2*n ∧ b ≤ 2*n+1 by unfold n;omega)
  change radialMass u i (R (2*n)) ≤ radialMass v j (R (2*n+1)) + ε at cmp
  rw [show R (2*n) = A n by unfold R;rw [ite_eq_left (by omega),show 2*n/2=n by omega],
    show R (2*n+1) = B n by unfold R;rw [ite_eq_right (by omega),show (2*n+1)/2=n by omega]] at cmp
  exact (bad n).not_ge cmp

theorem road_prices {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (charts : DomainCharts)
    (read : ∀ R : ℕ → ℝ, (∀ n, 0 < R n) → Tendsto R atTop atTop →
      ∃ G : ℕ → Ω → Config, (∀ n, MeasurePreserving (G n) μ (siteLaw critical)) ∧
        RoadReads μ G R (fun _ => 0)) : RoadPrices := by
  apply comparison_prices (μ:=μ)
  intro R rp inf
  obtain ⟨G,law,paths⟩ := read R rp inf
  exact ⟨G,law,comparison_of_roads charts law inf paths⟩

def surface (u i : ℝ) := limsup (radialMass u i) atTop

theorem mass_bdd (u i : ℝ) : IsBoundedUnder (· ≤ ·) atTop (radialMass u i) :=
  ⟨1,show ∀ᶠ N in atTop, radialMass u i N ≤ 1 from Eventually.of_forall fun _ => measureReal_le_one⟩

theorem mass_cobdd (u i : ℝ) : IsCoboundedUnder (· ≤ ·) atTop (radialMass u i) :=
  isCoboundedUnder_le_of_eventually_le _ (x:=0) (Eventually.of_forall fun _ => measureReal_nonneg)

theorem surface_bounds (u i : ℝ) : 0 ≤ surface u i ∧ surface u i ≤ 1 := by
  refine ⟨le_limsup_of_le (mass_bdd ..) ?_,limsup_le_of_le (mass_cobdd ..)
    (Eventually.of_forall fun _ => measureReal_le_one)⟩
  intro b low
  obtain ⟨N,ok⟩ := low.exists
  exact measureReal_nonneg.trans ok

theorem price_lower (prices : RoadPrices) {i j u v ε : ℝ}
    (ip : 0 < i) (ij : i < j) (wide : 4*j < v) (vu : v < u) (ep : 0 < ε) :
    ∀ᶠ N in atTop, surface u i ≤ radialMass v j N + ε := by
  obtain ⟨B,test⟩ := prices i j u v ε ip ij wide vu ep
  filter_upwards [eventually_ge_atTop B] with N low
  exact limsup_le_of_le (mass_cobdd ..) ((eventually_ge_atTop B).mono (fun M m => test M N m low))

theorem price_upper (u i : ℝ) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ N in atTop, radialMass u i N < surface u i + ε :=
  eventually_lt_add_pos_of_limsup_le (mass_bdd ..) le_rfl ep

theorem surface_nested (prices : RoadPrices) {i j u v : ℝ}
    (ip : 0 < i) (ij : i < j) (wide : 4*j < v) (vu : v < u) :
    surface u i ≤ surface v j := by
  by_contra! h
  have ep : 0 < (surface u i - surface v j)/2 := half_pos (sub_pos.mpr h)
  obtain ⟨_,l,r⟩ := ((price_lower prices ip ij wide vu ep).and (price_upper v j ep)).exists
  linarith

#print axioms road_prices
#print axioms surface_nested
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Rim
