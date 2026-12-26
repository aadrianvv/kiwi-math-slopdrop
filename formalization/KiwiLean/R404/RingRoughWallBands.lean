import KiwiLean.R404.RingRoughWallCommon

/-! Irrational opposite faces have a uniform lattice gap on a fixed
atlas. Consequently, whenever three pixels meet a small common box,
they share an arbitrarily long segment inside a slightly larger box. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
variable {k : ℕ}

def Bands (K M : ℕ) (u v : Rect) :=
  (u.xlo ≤ v.xhi + 2*K → u.xlo + M ≤ v.xhi) ∧
  (u.ylo ≤ v.yhi + 2*K → u.ylo + M ≤ v.yhi)

theorem low_separated {a b : ℝ} (ne : a ≠ b) (K M : ℕ) :
    ∀ᶠ n in atTop, ⌊a*meshRadius n⌋+1 ≤ ⌈b*meshRadius n⌉-1 + 2*K →
      ⌊a*meshRadius n⌋+1 + M ≤ ⌈b*meshRadius n⌉-1 := by
  have pos : Slope (fun n => ⌈b*meshRadius n⌉-1) b := by
    have low := ((Slope.floor (-b)).mul (-1)).add (-1)
    simpa [Int.floor_neg,sub_eq_add_neg] using low
  rcases ne.lt_or_gt with lt|gt
  · filter_upwards [(((Slope.floor a).add 1).add M).order pos lt] with n ok _
    exact ok
  filter_upwards [(pos.add (2*K+1)).order ((Slope.floor a).add 1) gt] with n ok bad
  omega

theorem clear_bands (k K M : ℕ) : ∀ᶠ n in atTop, ∀ p q : atlas k,
    Bands K M (pixelRect (meshRadius n) p.val) (pixelRect (meshRadius n) q.val) := by
  apply eventually_all.mpr
  intro p
  apply eventually_all.mpr
  intro q
  have no := (atlas_exists k).choose_spec.1.2
  exact (low_separated (no true p.val p.property q.val q.property).1 K M).and
    (low_separated (no false p.val p.property q.val q.property).1 K M)

theorem interval_lift {K M : ℕ} (a : ℤ) (lo hi : Fin 3 → ℤ)
    (low : ∀ i, lo i ≤ a+K) (high : ∀ i, a-K ≤ hi i)
    (bands : ∀ i j, lo i ≤ hi j + 2*K → lo i + M ≤ hi j) :
    ∃ z, a-K-M ≤ z ∧ z ≤ a+K ∧ ∀ i, lo i ≤ z ∧ z+M ≤ hi i := by
  obtain ⟨i,_,best⟩ := Finset.exists_max_image Finset.univ lo Finset.univ_nonempty
  refine ⟨max (a-K-M) (lo i),le_max_left ..,max_le (by omega) (low i),?_⟩
  intro j
  have lim := bands i j (by have := low i;have := high j;omega)
  exact ⟨(best j (Finset.mem_univ _)).trans (le_max_right ..),by have := high j;omega⟩

theorem long_piece {U : Set Site} {M : ℕ} (x y : ℤ)
    (sub : ∀ j : Fin M, (x,y+j.val) ∈ U) : Abundant U M := by
  let f : Fin M → Site := fun j => (x,y+j.val)
  have inj : Function.Injective f := by
    intro i j eq
    have e : y+i.val = y+j.val := congrArg Prod.snd eq
    omega
  refine ⟨Finset.univ.image f,by simp [Finset.card_image_of_injective _ inj],?_⟩
  intro z hz
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
  exact sub j

#print axioms clear_bands
#print axioms interval_lift
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
