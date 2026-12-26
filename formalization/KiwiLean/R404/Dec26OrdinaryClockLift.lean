import KiwiLean.R404.Dec26OrdinaryCurveClock
import Mathlib.Algebra.Order.Floor.Ring

/-! Extend an arbitrary continuous increasing one-turn clock to the
entire real line, including an arbitrary starting angle. The extension
is a genuine order isomorphism commuting with translation by one. -/
noncomputable section
namespace KiwiLean.R404.OrdinaryClock
open Set unitInterval
open scoped unitInterval

def fracI (x : ℝ) : I := ⟨Int.fract x,Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
def lift (f : I→ℝ) (x : ℝ) : ℝ := ↑⌊x⌋ + f (fracI x)

theorem lift_add_one (f : I→ℝ) (x : ℝ) : lift f (x+1) = lift f x+1 := by
  have eq : fracI (x+1)=fracI x := Subtype.ext (Int.fract_add_one x)
  simp only [lift,Int.floor_add_one,Int.cast_add,Int.cast_one,eq]
  ring

theorem lift_on_I (f : I→ℝ) (period : f 1=f 0+1) (t : I) : lift f (t:ℝ)=f t := by
  rcases lt_or_eq_of_le t.2.2 with small|one
  · have zero := Int.floor_eq_zero_iff.mpr ⟨t.2.1,small⟩
    have old : fracI (t:ℝ)=t := Subtype.ext (Int.fract_eq_self.mpr ⟨t.2.1,small⟩)
    simp only [lift,zero,Int.cast_zero,old,zero_add]
  · have eq : t=(1:I) := Subtype.ext one
    have z : fracI 1=0 := Subtype.ext (by simp [fracI])
    rw [eq,period]
    change (↑⌊(1:ℝ)⌋:ℝ)+f (fracI 1) = f 0+1
    rw [z,Int.floor_one,Int.cast_one,add_comm]

theorem lift_strict (f : I→ℝ) (inc : StrictMono f) (period : f 1=f 0+1) :
    StrictMono (lift f) := by
  intro a b lt
  have mono := Int.floor_mono lt.le
  rcases lt_or_eq_of_le mono with gap|same
  · have lhs : f (fracI a) < f 0+1 := (inc (show fracI a < (1:I) from show Int.fract a < (1:ℝ) from Int.fract_lt_one a)).trans_eq period
    have rhs : f 0 ≤ f (fracI b) := inc.monotone bot_le
    have step : ((⌊a⌋:ℤ):ℝ)+1 ≤ ⌊b⌋ := by exact_mod_cast (show ⌊a⌋+1 ≤ ⌊b⌋ by omega)
    dsimp only [lift]
    linarith
  · have part : fracI a < fracI b := by
      change a-↑⌊a⌋ < b-↑⌊b⌋
      rw [same]
      exact sub_lt_sub_right lt _
    dsimp only [lift]
    rw [same]
    linarith only [inc part]

theorem lift_onto (f : I→ℝ) (cont : Continuous f) (period : f 1=f 0+1) :
    Function.Surjective (lift f) := by
  intro y
  let k := ⌊y-f 0⌋
  have l : f 0 ≤ y-(k:ℝ) := by linarith only [Int.floor_le (y-f 0)]
  have r : y-(k:ℝ)<f 1 := by rw [period]; linarith only [Int.lt_floor_add_one (y-f 0)]
  obtain ⟨t,eq⟩ := intermediate_value_univ (0:I) (1:I) cont (show y-(k:ℝ) ∈ Icc (f 0) (f 1) from ⟨l,r.le⟩)
  have st : (t:ℝ)<1 := lt_of_le_of_ne t.2.2 (fun h => by
    have h' : t=(1:I) := Subtype.ext h
    exact (h' ▸ eq).not_gt r)
  have ft : ⌊(t:ℝ)⌋=0 := Int.floor_eq_zero_iff.mpr ⟨t.2.1,st⟩
  have fr : fracI ((k:ℝ)+(t:ℝ))=t := Subtype.ext ((Int.fract_intCast_add k t.val).trans (Int.fract_eq_self.mpr ⟨t.2.1,st⟩))
  refine ⟨(k:ℝ)+t,?_⟩
  rw [lift,Int.floor_intCast_add,ft,add_zero,fr,eq]
  ring

theorem positive_lift (f : I→ℝ) (cont : Continuous f) (inc : StrictMono f) (period : f 1=f 0+1) :
    ∃ e : ℝ ≃o ℝ, (∀ t : I, e t=f t) ∧ ∀ x : ℝ, e (x+1)=e x+1 :=
  ⟨(lift_strict f inc period).orderIsoOfSurjective _ (lift_onto f cont period),lift_on_I f period,lift_add_one f⟩

#print axioms positive_lift
end KiwiLean.R404.OrdinaryClock
end

