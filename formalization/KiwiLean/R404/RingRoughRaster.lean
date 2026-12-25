import KiwiLean.R404.RingRoughPaintOracle

/-! Raster observations use unmodified open paths in the physical
pixel domain with the coarse cells and painted squares removed. No
microscopic mask or colour assignment is needed to read the matrix. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R404.GPSRoom
open scoped Topology Classical

def rasterDomain (γ : ℝ) (B : Finset Site) (T : PixelTest) (n : ℕ) :=
  pixelSites T.domain (meshRadius n) ∩ {x | cell ⌊γ*meshRadius n⌋₊ x ∉ B}

def rasterLive {k : ℕ} (γ : ℝ) (B : Finset Site) (y : Tuple k) (T : PixelTest) (i : Fin k) :=
  hitsPixel T.domain (γ • y i) ∧ latticeFloorSite 1 (y i) ∉ B

def rasterPort {k : ℕ} (γ : ℝ) (y : Tuple k) (F : Finset Pixel) (i : Fin k) :=
  hitsPixel F (γ • y i)

def rasterInc {k : ℕ} (γ : ℝ) (B : Finset Site) (y : Tuple k) (T : PixelTest) :=
  contact (rasterLive γ B y T) (rasterPort γ y T.left) (rasterPort γ y T.right)

def rasterSignal {k : ℕ} (γ δ : ℝ) (B : Finset Site) (y : Tuple k) (T : PixelTest)
    (pair : Bank k × Bank k) (n : ℕ) :=
  paintSignal (points γ n y) ⌊δ*meshRadius n⌋₊ (rasterDomain γ B T n)
    (pixelSites T.left (meshRadius n)) (pixelSites T.right (meshRadius n)) (rasterInc γ B y T) pair

def rasterPainted {k : ℕ} (γ δ : ℝ) (B : Finset Site) (y : Tuple k) (T : PixelTest)
    (σ : Fin k → Bool) (n : ℕ) : Set Config :=
  {ω | T.read (meshRadius n) (mask ⌊γ*meshRadius n⌋₊ B (tuplePaint γ δ y σ n ω))}

def rasterClear {k : ℕ} (γ δ : ℝ) (B : Finset Site) (y : Tuple k) (T : PixelTest) :=
  ∀ᶠ n in atTop, FixedPaint (points γ n y) ⌊δ*meshRadius n⌋₊ (rasterDomain γ B T n)
    (pixelSites T.left (meshRadius n)) (pixelSites T.right (meshRadius n))
    (rasterLive γ B y T) (rasterPort γ y T.left) (rasterPort γ y T.right)

theorem raster_clear {γ : ℝ} (gp : 0 < γ) (B : Finset Site) (k : ℕ) (T : PixelTest) :
    ∀ᵐ y : Tuple k, Function.Injective y → ∀ᶠ δ in 𝓝[>] (0:ℝ), rasterClear γ δ B y T := by
  filter_upwards [paint_cell gp k,paint_pixel gp k T.domain,paint_pixel gp k T.left,
    paint_pixel gp k T.right] with y label domain left right
  intro inj
  have far (i j : Fin k) : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop, i ≠ j →
      2*⌊δ*meshRadius n⌋₊+1 < latticeDist (points γ n y i) (points γ n y j) := by
    by_cases same : i = j
    · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ h => (h same).elim
    have pos := mul_pos gp (dist_pos.mpr (inj.ne same))
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (show 0 < γ*dist (y i) (y j)/4 by positivity)).filter_mono
        nhdsWithin_le_nhds] with δ dp small
    have dp' : 0 < δ := dp
    filter_upwards [(dist_limit gp y i j).eventually_const_lt
      (show 3*δ < γ*dist (y i) (y j) by linarith only [small,pos]),
      (mesh_big.const_mul_atTop dp').eventually (eventually_ge_atTop (1:ℝ))] with n high low
    intro _
    rw [lt_div_iff₀ (mesh_pos n)] at high
    exact_mod_cast (show 2*(⌊δ*meshRadius n⌋₊:ℝ)+1 < (latticeDist (points γ n y i) (points γ n y j):ℝ)
      by linarith only [low,high,Nat.floor_le (mul_nonneg dp'.le (mesh_pos n).le)])
  filter_upwards [label,domain,left,right,self_mem_nhdsWithin,
    eventually_all.mpr fun i => eventually_all.mpr (far i)] with δ a b c d dp sep
  filter_upwards [a,b,c,d,(mesh_big.const_mul_atTop (show 0 < δ from dp)).eventually
    (eventually_ge_atTop (1:ℝ)),eventually_all.mpr fun i => eventually_all.mpr (sep i)]
    with n aa bb cc dd low away
  refine ⟨(Nat.one_le_floor_iff _).mpr low,fun {i j} => away i j,?_⟩
  intro i x hx
  exact ⟨and_congr (bb i x hx) (by simp only [mem_ofPred_eq,aa i x hx]),cc i x hx,dd i x hx⟩

theorem raster_cauchy {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {G : ℕ → Ω → Config} {k : ℕ} {γ δ : ℝ} {y : Tuple k} {B : Finset Site} {T : PixelTest}
    (clear : rasterClear γ δ B y T)
    (tests : ∀ pair, eventCauchy μ (fun n => G n ⁻¹' rasterSignal γ δ B y T pair n))
    (σ : Fin k → Bool) :
    eventCauchy μ (fun n => G n ⁻¹' rasterPainted γ δ B y T σ n) := by
  apply eventCauchy_approx
  intro ε ep
  refine ⟨_,eventCauchy_formula μ _ tests (paintAnswer σ (rasterInc γ B y T)),?_⟩
  filter_upwards [clear] with n ok
  have eq : G n ⁻¹' rasterPainted γ δ B y T σ n =
      {ω | paintAnswer σ (rasterInc γ B y T)
        (fun pair => decide (ω ∈ G n ⁻¹' rasterSignal γ δ B y T pair n))} := by
    ext ω
    have dom : openSites (mask ⌊γ*meshRadius n⌋₊ B (tuplePaint γ δ y σ n (G n ω))) ∩
        pixelSites T.domain (meshRadius n) =
        {x | x ∈ rasterDomain γ B T n ∧ tuplePaint γ δ y σ n (G n ω) x = true} := by
      ext x
      by_cases inside : cell ⌊γ*meshRadius n⌋₊ x ∈ B <;>
        simp [openSites,mask,rasterDomain,inside,and_comm]
    simp only [mem_preimage,rasterPainted,mem_ofPred_eq,PixelTest.read,dom]
    exact ok.exact σ (G n ω)
  rw [eq]
  simp [errors,ep.le]

#print axioms raster_clear
#print axioms raster_cauchy
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
