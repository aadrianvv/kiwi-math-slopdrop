import KiwiLean.R404.Dec26OrdinaryGlobalClock
import KiwiLean.R404.Dec26OrdinaryGenuinePortraits

/-! Each allowed physical honeycomb portrait is exactly the same polygon
with a positive global degree-one clock, including arbitrary cyclic
starting phase. No linear-speed assumption about a published loop. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.CCKInterface
open Set unitInterval Function OrdinaryClock OrdinaryLoopMetric
open scoped unitInterval
variable {X : Type*}

def at_phase (d : Step→ℝ→X) (a : ℤ→Step) (x : ℝ) : X := d (a ⌊x⌋) (Int.fract x)
def one_turn (d : Step→ℝ→X) (p : ℤ) (a : ℤ→Step) (u : ℝ) : X := at_phase d a (p*u)

theorem one_turn_periodic (d : Step→ℝ→X) {p : ℤ} {w : Config} {a : ℤ→Step} (c : IsCycle p w a) :
    Periodic (one_turn d p a) 1 := by
  intro u
  simp only [one_turn,at_phase,mul_add,mul_one,Int.floor_add_intCast,Int.fract_add_intCast,c.repeat_step]

theorem read_phase (d : Step→ℝ→X) (joins : ∀ e f, last e=first f → d e 1=d f 0)
    {p : ℤ} {w : Config} {a : ℤ→Step} (c : IsCycle p w a) (x : ℝ) (k : ℤ)
    (l : (k:ℝ) ≤ x) (h : x ≤ (k:ℝ)+1) : at_phase d a x=d (a k) (x-k) := by
  rcases h.lt_or_eq with lt|eq
  · simp only [at_phase,Int.fract,Int.floor_eq_iff.mpr ⟨l,lt⟩]
  · have eq' : x=((k+1:ℤ):ℝ) := by simpa only [Int.cast_add,Int.cast_one] using eq
    rw [at_phase,eq',Int.floor_intCast,Int.fract_intCast,Int.cast_add,Int.cast_one,add_sub_cancel_left]
    exact (joins _ _ (c.follows k)).symm

theorem portraits_are_turns (d : Step→ℝ→X) (joins : ∀ e f, last e=first f → d e 1=d f 0)
    {p : ℤ} {w : Config} {a : ℤ→Step} (c : IsCycle p w a) (γ : I→X) :
    γ ∈ portraits d p a ↔ ∃ e : Turn, ∀ t : I, γ t=one_turn d p a (e t) := by
  have pp : (0:ℝ)<p := by exact_mod_cast c.positive
  constructor
  · rintro ⟨h,cont,inc,period,reads⟩
    let f (t : I) := h t/(p:ℝ)
    have one : f 1=f 0+1 := by dsimp [f]; rw [period]; field_simp [pp.ne']
    obtain ⟨e,te⟩ := extend_turn f (cont.div_const _) (fun _ _ lt => div_lt_div_of_pos_right (inc lt) pp) one
    refine ⟨e,fun t => ?_⟩
    have eq : (p:ℝ)*e t=h t := by rw [te];dsimp [f];field_simp
    calc γ t = d (a ⌊h t⌋) (h t-⌊h t⌋) := reads t _ (Int.floor_le _) (Int.lt_floor_add_one _).le
         _ = one_turn d p a (e t) := by rw [one_turn,eq];rfl
  · rintro ⟨e,reads⟩
    let h (t:I) := (p:ℝ)*e t
    refine ⟨h,continuous_const.mul (e.iso.continuous.comp continuous_subtype_val),
      (fun _ _ lt => mul_lt_mul_of_pos_left (e.iso.strictMono lt) pp),?_,?_⟩
    · have eq := e.advance 0
      simp only [zero_add] at eq
      dsimp [h]
      rw [eq]; ring
    · intro t k l r
      exact (reads t).trans (read_phase d joins c (h t) k l r)

#print axioms portraits_are_turns
end KiwiLean.R404.Triangular.GPSPlane.CCKInterface
end

