import KiwiLean.P5d.SegmentLaw
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.Order.ProjIcc
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

namespace KiwiLean.P5e.Restart
open MeasureTheory ProbabilityTheory Filter Set KiwiLean.P5d
open scoped NNReal ENNReal Topology

noncomputable section
set_option maxHeartbeats 1000000

abbrev Path := C(ℝ≥0, VectorD 2)
abbrev Piece := WalkPath 2
abbrev Tape := ℕ → Piece

def time (u : ↥unitInterval) : ℝ≥0 := ⟨u,u.property.1⟩

@[simp] theorem time_coe (u : ↥unitInterval) : (time u : ℝ) = u := rfl
@[simp] theorem time_zero : time 0 = 0 := rfl
@[simp] theorem time_one : time 1 = 1 := rfl

theorem time_continuous : Continuous time := by unfold time; fun_prop

def cut (x : Path) (i : ℕ) : Piece where
  toFun u := x (i + time u) - x i
  continuous_toFun := (x.continuous.comp (continuous_const.add time_continuous)).sub
    continuous_const

def shift (x : Path) (s : ℝ≥0) : Path where
  toFun t := x (s+t) - x s
  continuous_toFun := (x.continuous.comp (continuous_const.add continuous_id)).sub
    continuous_const

theorem shift_continuous : Continuous (fun z : Path × ℝ≥0 => shift z.1 z.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : (Path × ℝ≥0) × ℝ≥0 => z.1.1 (z.1.2 + z.2) - z.1.1 z.1.2)
  fun_prop

theorem shift_meas {Ω : Type*} [MeasurableSpace Ω] {X : Ω → Path} {S : Ω → ℝ≥0}
    (hX : Measurable X) (hS : Measurable S) :
    Measurable (fun ω => shift (X ω) (S ω)) :=
  shift_continuous.measurable.comp (hX.prodMk hS)

@[simp] theorem shift_apply (x : Path) (s t : ℝ≥0) : shift x s t = x (s+t)-x s := rfl

theorem shift_add (x : Path) (s t : ℝ≥0) : shift (shift x s) t = shift x (s+t) := by
  ext u j
  simp [add_assoc]

def Agree (s : ℝ≥0) (x y : Path) : Prop := ∀ t ≤ s, x t = y t

def Known (s : ℝ≥0) (A : Set Path) : Prop :=
  MeasurableSet A ∧ ∀ x y, Agree s x y → (x ∈ A ↔ y ∈ A)

theorem Known.later {s t : ℝ≥0} {A : Set Path} (h : Known s A) (hst : s ≤ t) :
    Known t A := ⟨h.1,fun x y he => h.2 x y (fun u hu => he u (hu.trans hst))⟩

theorem exists_cell (s : ℝ≥0) : ∃ (i : ℕ) (u : ↥unitInterval), s = i + time u := by
  let i := ⌊(s:ℝ)⌋₊
  have ha : (i:ℝ) ≤ s := Nat.floor_le s.property
  have hb : (s:ℝ) < i+1 := Nat.lt_floor_add_one _
  refine ⟨i,⟨(s:ℝ)-i,sub_nonneg.mpr ha,by linarith⟩,?_⟩
  apply NNReal.eq
  rw [NNReal.coe_add,NNReal.coe_natCast,time_coe]
  change (s:ℝ) = i + ((s:ℝ)-i)
  ring

theorem path_ext {x y : Path} (h : x 0 = y 0) (hc : ∀ i, cut x i = cut y i) : x = y := by
  have he (i : ℕ) (u : ↥unitInterval) : x (i + time u)-x i = y (i+time u)-y i :=
    DFunLike.congr_fun (hc i) u
  have hi (i : ℕ) : x i = y i := by
    induction i with
    | zero => simpa using h
    | succ i ih =>
      have hh := he i 1
      rw [ih,time_one] at hh
      rw [Nat.cast_succ]
      exact sub_left_inj.mp hh
  apply ContinuousMap.ext
  intro t
  obtain ⟨i,u,rfl⟩ := exists_cell t
  have hh := he i u
  rw [hi] at hh
  exact sub_left_inj.mp hh

end
end KiwiLean.P5e.Restart
