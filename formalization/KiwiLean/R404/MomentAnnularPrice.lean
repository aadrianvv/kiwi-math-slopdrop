import KiwiLean.R404.MomentAnnular

/-! # The uniform error bound for arbitrary masks and arbitrary guard parameters -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot
open scoped ENNReal NNReal Topology Classical


theorem separated_disks {k : ℕ} {γ ρ : ℝ} (gp : 0 < γ) (pos : 0 < ρ)
    {y : Tuple k} (dist : Pairwise fun a b => 7*ρ < γ*dist (y a) (y b)) :
    ∀ᶠ i in atTop, Spaced (Finset.univ.image (points γ i y)) (2*⌊3*ρ*meshRadius i⌋₊+1) := by
  have sep (a b : Fin k) : ∀ᶠ i in atTop, a ≠ b →
      2*⌊3*ρ*meshRadius i⌋₊+1 ≤ latticeDist (points γ i y a) (points γ i y b) := by
    by_cases ne : a = b
    · exact Eventually.of_forall fun _ h => (h ne).elim
    filter_upwards [(dist_limit gp y a b).eventually_const_lt (dist ne)] with i hi
    intro _
    have far := (lt_div_iff₀ (mesh_pos i)).mp hi
    have le := Nat.floor_le (by have := mesh_pos i;positivity : 0 ≤ 3*ρ*meshRadius i)
    exact_mod_cast (show 2*(↑⌊3*ρ*meshRadius i⌋₊:ℝ) <
      ↑(latticeDist (points γ i y a) (points γ i y b)) by
      linarith only [le,far,mul_pos pos (mesh_pos i)])
  filter_upwards [eventually_all.mpr fun a => eventually_all.mpr (sep a)] with i big
  intro a ha b hb ne
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hb
  exact big j l (fun eq => ne (congrArg _ eq))

theorem annular_approx {d : ℝ} (dp : 0 < d)
    (order : Clock.PowerOrder (fun R => Clock.weight (Clock.diskExit R)) d)
    {k : ℕ} {e γ ρ : ℝ} (gp : 0 < γ) (pos : 0 < ρ) (small : 4*ρ ≤ e)
    {y : Tuple k} (dist : Pairwise fun a b => 7*ρ < γ*dist (y a) (y b))
    {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ i in atTop, ∀ S B t,
      annular e γ ρ δ S B y t i ≤ conditional e γ ρ S B y t i + ε := by
  let c := ε/(2*(k+1:ℝ))
  have cp : 0 < c := by unfold c;positivity
  obtain ⟨a,bs,ap⟩ := ((bands_rare dp order pos
    (show 0 < ρ/4 by positivity) cp).and self_mem_nhdsWithin).exists
  filter_upwards [bands_rare dp order pos (show 0 < a from ap) cp] with δ rb
  filter_upwards [separated_disks gp pos dist,mesh_big.eventually bs,mesh_big.eventually rb,
    mesh_big.eventually (eventually_ge_atTop (5/ρ))] with i sep right left lo
  intro S B t
  let R := meshRadius i
  let A := Finset.univ.image (points γ i y)
  let L := ⌊3*ρ*R⌋₊
  let s := ⌊ρ/4*R⌋₊
  have rp : 0 < R := mesh_pos i
  have large : 5 ≤ ρ*R := by rw [mul_comm];exact (div_le_iff₀ pos).mp lo
  have sides : 2*(ρ*R+2) ≤ (L:ℝ) := by
    have near : 3*ρ*R < (L:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [large,near]
  have low : (s:ℝ) ≤ ρ/4*R := Nat.floor_le (by positivity)
  have deep : s < microRadius e R := by
    have top : (↑⌊e*R⌋₊:ℝ) ≤ (microRadius e R:ℝ) := Nat.cast_le.mpr (le_max_right _ _)
    apply Nat.cast_lt (α:=ℝ) |>.mp
    linarith only [top,Nat.lt_floor_add_one (e*R),mul_le_mul_of_nonneg_right small rp.le,large,low]
  have near : 2*(s:ℝ) < ρ*R := by linarith only [large,low]
  have sl : s ≤ L := Nat.cast_le (α:=ℝ) |>.mp (by linarith only [large,sides,low])
  have card : (A.card:ℝ) ≤ k := Nat.cast_le.mpr (Finset.card_image_le.trans (by simp))
  apply (long_approx (mul_pos pos rp).le sides sep left.1 left.2.1 right.2.1 deep near sl cp.le
    left.2.2 right.2.2 (guard S B γ t i)).trans
  apply add_le_add le_rfl
  change 2 * (A.card:ℝ) * c ≤ ε
  calc
    _ ≤ 2 * (k+1:ℝ) * c := by gcongr;linarith
    _ = ε := mul_div_cancel₀ _ (by positivity)

#print axioms annular_approx
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
