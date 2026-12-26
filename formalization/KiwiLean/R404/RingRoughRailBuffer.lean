import KiwiLean.R404.RingRoughRailSlots

/-! For a fixed resolution, buffered active patches are fully inside
the parent domain and constant with respect to each old terminal.
The patch radius itself is macroscopic, and opposite rails differ by
at least three such radii. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks.Plan
variable {A : Banks} {w : Seam.Window} {p q : Tile} (D : Plan A w p q) {m : ℕ}

def Geometry (m : ℕ) :=
  ∃ e : ℝ, 0 < e ∧ ∀ᶠ n in atTop,
    e*meshRadius n ≤ (railRadius m n:ℝ) ∧
    2*railRadius m n ≤ railWidth m n ∧
    3*(railRadius m n:ℤ) < baseLine D.u n - baseLine D.l n ∧
    ∀ b, offLevels (borders A w p q n)
      (rail (baseLine D.l n) (baseLine D.u n) b) (railWidth m n)

theorem geometry (a : RatedSet A) (b : Rated p) (c : Rated q) (far : Remote p q) :
    ∀ᶠ m in atTop, D.Geometry m := by
  obtain ⟨B,_,good⟩ := D.frames a b c far
  filter_upwards [good,eventually_ge_atTop (3:ℕ)] with m frames big
  have mp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have cut : (2:ℝ)*(1/(m:ℝ)^9) < 1/(m:ℝ) := by
    have le : 3 ≤ (m:ℝ) := by exact_mod_cast big
    have gt : 2 < (m:ℝ)^8 := by
      exact lt_of_lt_of_le (by norm_num : (2:ℝ) < 3^8)
        (pow_le_pow_left₀ (by norm_num) le 8)
    field_simp
    linarith
  let e := 1/(m:ℝ)^9
  have ep : 0 < e := by unfold e;positivity
  have rad : Slope (fun n => (railRadius m n:ℤ)) e := radius_slope m
  have tiny : ∀ᶠ n in atTop, e/2*meshRadius n ≤ (railRadius m n:ℝ) := by
    unfold Slope at rad
    filter_upwards [rad.eventually_const_lt (show e/2 < e by linarith)] with n h
    simpa only [Int.cast_natCast] using ((lt_div_iff₀ (mesh_pos n)).mp h).le
  have thick := (rad.mul 2).order (width_slope m) (by simpa only [Int.cast_ofNat] using cut)
  refine ⟨e/2,half_pos ep,?_⟩
  filter_upwards [frames,tiny,thick] with n F sm wide
  have twice : 2*railRadius m n ≤ railWidth m n := by exact_mod_cast wide
  have step : (railRadius m n:ℤ) + (railWidth m n:ℤ) < baseLine D.u n - baseLine D.l n :=
    F.railGap
  exact ⟨sm,twice,by omega,F.clear⟩

theorem buffer {j : D.Label m} (size : D.Geometry m)
    (act : ∀ᶠ n in atTop, D.enable m n j) :
    ∀ᶠ n in atTop, ∀ z ∈ boxAround (D.pt m n j) (railWidth m n),
      z ∈ slab A w n ∧ (z ∈ (p n).sites ↔ D.pt m n j ∈ (p n).sites) ∧
      (z ∈ (q n).sites ↔ D.pt m n j ∈ (q n).sites) := by
  obtain ⟨_,_,all⟩ := size
  filter_upwards [all,act] with n g h z hz
  obtain ⟨f,l,r⟩ := kit_fixed A w p q n
  exact ⟨(stable_tile (z:=D.pt m n j) f (g.2.2.2 j.1) h.2 hz).mpr h.1,
    stable_tile (z:=D.pt m n j) l (g.2.2.2 j.1) h.2 hz,stable_tile (z:=D.pt m n j) r (g.2.2.2 j.1) h.2 hz⟩

theorem rail_span {j : D.Label m} (size : D.Geometry m)
    (act : ∀ᶠ n in atTop, D.enable m n j) (side : Bool) (M : ℕ) :
    ∀ᶠ n in atTop, Abundant (slab A (w.cut true side D.l D.u) n ∩ (D.patch m j n).sites) M := by
  have buf := D.buffer size act
  obtain ⟨e,ep,all⟩ := size
  filter_upwards [buf,all,(mesh_big.const_mul_atTop ep).eventually
    (eventually_ge_atTop (M:ℝ))] with n good g long
  have low : M ≤ railRadius m n := by exact_mod_cast long.trans g.1
  let c := D.pt m n j
  apply long_piece c.1 c.2
  intro t
  let z : Site := (c.1,c.2+t.val)
  have near : latticeDist c z ≤ railRadius m n := by
    simp only [z,latticeDist,siteRadius,Prod.fst_sub,Prod.snd_sub];omega
  have inside := (good z (near.trans (by have := g.2.1;omega))).1
  rw [slab_cut A w D.l D.u D.left D.right,patch,Rect.box_sites]
  refine ⟨⟨inside,?_⟩,near⟩
  have := g.2.2.1
  simp only [room,c,pt,Seam.center,rail]
  split_ifs <;> simp only [mem_ofPred_eq] <;> omega

#print axioms geometry
#print axioms rail_span
end Banks.Plan
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
