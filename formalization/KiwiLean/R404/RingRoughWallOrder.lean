import KiwiLean.R404.RingRoughBankAngular

/-! At each limiting axial level there is a single lattice reference
line. Equal limiting coordinates then differ by fixed integer offsets,
so clipping and one-step shifts cannot switch order infinitely often. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
abbrev Level := ℕ → ℤ

def Slope (f : Level) (x : ℝ) : Prop :=
  Tendsto (fun n => (f n:ℝ) / meshRadius n) atTop (𝓝 x)

structure Lines where
  cut : ℝ → Level
  tracks : ∀ x, Slope (cut x) x

def Tracks (L : Lines) (f : Level) : Prop := ∃ x d, ∀ᶠ n in atTop, f n = L.cut x n + d

variable {L : Lines} {f g : Level} {x y : ℝ}

theorem Slope.add (h : Slope f x) (d : ℤ) : Slope (fun n => f n+d) x := by
  have sm : Tendsto (fun n => (d:ℝ)/meshRadius n) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,div_eq_mul_inv,mul_zero] using
      (tendsto_inv_atTop_zero.comp mesh_big).const_mul (d:ℝ)
  unfold Slope at *
  simpa only [Int.cast_add,add_div,add_zero] using h.add sm

theorem Slope.floor (x : ℝ) : Slope (fun n => ⌊x*meshRadius n⌋) x := by
  have low : Tendsto (fun n => x-(meshRadius n)⁻¹) atTop (𝓝 x) := by
    simpa only [Function.comp_apply,sub_zero] using (tendsto_inv_atTop_zero.comp mesh_big).const_sub x
  apply low.squeeze tendsto_const_nhds
  · intro n
    rw [le_div_iff₀ (mesh_pos n),sub_mul,inv_mul_cancel₀ (mesh_pos n).ne']
    exact (sub_lt_iff_lt_add.mpr (Int.lt_floor_add_one _)).le
  exact fun n => (div_le_iff₀ (mesh_pos n)).mpr (Int.floor_le _)

theorem Slope.order (a : Slope f x) (b : Slope g y) (xy : x < y) :
    ∀ᶠ n in atTop, f n ≤ g n := by
  unfold Slope at *
  filter_upwards [a.eventually_lt b xy] with n lt
  exact_mod_cast ((div_lt_div_iff_of_pos_right (mesh_pos n)).mp lt).le

theorem Tracks.congr (a : Tracks L f) (eq : f =ᶠ[atTop] g) : Tracks L g := by
  obtain ⟨x,d,h⟩ := a
  exact ⟨x,d,eq.symm.trans h⟩

theorem Tracks.add (a : Tracks L f) (c : ℤ) : Tracks L (fun n => f n+c) := by
  obtain ⟨x,d,h⟩ := a
  refine ⟨x,d+c,?_⟩
  filter_upwards [h] with n eq
  rw [eq,add_assoc]

theorem Tracks.limit (a : Tracks L f) : ∃ x, Slope f x := by
  obtain ⟨x,d,h⟩ := a
  refine ⟨x,?_⟩
  have t := (L.tracks x).add d
  unfold Slope at *
  exact t.congr' (h.mono fun n eq => by simp only [eq])

theorem Tracks.order (a : Tracks L f) (b : Tracks L g) :
    (∀ᶠ n in atTop, f n ≤ g n) ∨ ∀ᶠ n in atTop, g n ≤ f n := by
  obtain ⟨x,d,h⟩ := a
  obtain ⟨y,c,k⟩ := b
  rcases lt_trichotomy x y with lt|rfl|gt
  · left
    filter_upwards [h,k,((L.tracks x).add d).order ((L.tracks y).add c) lt] with n e t l
    rwa [e,t]
  · rcases le_total d c with le | le
    · left; filter_upwards [h,k] with n e t;omega
    right; filter_upwards [h,k] with n e t;omega
  right
  filter_upwards [h,k,((L.tracks y).add c).order ((L.tracks x).add d) gt] with n e t l
  rwa [e,t]

theorem Tracks.min (a : Tracks L f) (b : Tracks L g) : Tracks L (fun n => min (f n) (g n)) := by
  rcases a.order b with le|le
  · exact a.congr (le.mono fun _ h => (min_eq_left h).symm)
  exact b.congr (le.mono fun _ h => (min_eq_right h).symm)

theorem Tracks.max (a : Tracks L f) (b : Tracks L g) : Tracks L (fun n => max (f n) (g n)) := by
  rcases a.order b with le|le
  · exact b.congr (le.mono fun _ h => (max_eq_right h).symm)
  exact a.congr (le.mono fun _ h => (max_eq_left h).symm)

#print axioms Tracks.limit
#print axioms Tracks.order
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
