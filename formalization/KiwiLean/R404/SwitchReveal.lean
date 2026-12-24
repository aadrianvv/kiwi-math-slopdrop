import KiwiLean.R404.BlockBoard
import KiwiLean.R404.FiniteBernoulliRusso
import KiwiLean.R404.TriangularClockThreads

/-! Reveal the vertices incident to a pair of reached vertices of
opposite colours. The closure under this rule is determined by the
colours that it reads. At density one half the simultaneous flip of
all unrevealed variables is an exact measure-preserving involution. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Switch
open Set MeasureTheory Function KiwiLean.R398.Arm Pivotal
open scoped Classical

inductive Seen (U : Set Site) (a b : Site) (ω : Config) : Site → Prop
  | left : Seen U a b ω a
  | right : Seen U a b ω b
  | add {x y w : Site} : Seen U a b ω x → Seen U a b ω y → ω x ≠ ω y →
      w ∈ U → adjacent x w → adjacent y w → Seen U a b ω w

variable {U : Set Site} {a b : Site} {ω ν : Config}

def reverseFree (U : Set Site) (a b : Site) (ω : Config) : Config :=
  fun x => if Seen U a b ω x then ω x else !ω x

theorem Seen.mem (ha : a ∈ U) (hb : b ∈ U) {x : Site} (h : Seen U a b ω x) : x ∈ U := by
  cases h with
  | left => exact ha
  | right => exact hb
  | add _ _ _ inside _ _ => exact inside

theorem Seen.stable (agree : ∀ x, Seen U a b ω x → ω x = ν x) (q : Site) :
    Seen U a b ω q ↔ Seen U a b ν q := by
  constructor
  · intro h
    induction h with
    | left => exact .left
    | right => exact .right
    | @add x y w hx hy ne inside xv yv ix iy =>
      exact .add ix iy (by rwa [←agree _ hx,←agree _ hy]) inside xv yv
  intro h
  induction h with
  | left => exact .left
  | right => exact .right
  | @add x y w _ _ ne inside xv yv ix iy =>
    exact .add ix iy (by rwa [agree _ ix,agree _ iy]) inside xv yv

theorem reverseFree_involutive (U : Set Site) (a b : Site) : Involutive (reverseFree U a b) := by
  intro ω
  have eq := Seen.stable (U:=U) (a:=a) (b:=b) (ω:=ω) (ν:=reverseFree U a b ω)
    (fun _ hx => (ite_eq_left hx).symm)
  funext x
  by_cases h : Seen U a b ω x
  · rw [reverseFree,ite_eq_left ((eq _).mp h),reverseFree,ite_eq_left h]
  rw [reverseFree,ite_eq_right (mt (eq _).mpr h),reverseFree,ite_eq_right h,Bool.not_not]

theorem reverseFree_local (ha : a ∈ U) (hb : b ∈ U) (agree : EqOn ω ν U) :
    EqOn (reverseFree U a b ω) (reverseFree U a b ν) U := by
  intro x hx
  have eq := Seen.stable (ω:=ω) (ν:=ν) (fun _ h => agree (Seen.mem ha hb h)) x
  rw [reverseFree,reverseFree,eq,agree hx]

theorem critical_permutation {α : Type*} [Fintype α] (e : Equiv.Perm (α → Bool))
    (E : Set (α → Bool)) :
    (finiteColorLaw critical).real (e ⁻¹' E) = (finiteColorLaw critical).real E := by
  rw [finiteColorLaw_real_as_weight,finiteColorLaw_real_as_weight]
  have eq : colorWeight (critical:ℝ) ∘ e = colorWeight (critical:ℝ) := by
    funext x
    apply Finset.prod_congr rfl
    intro i _
    change boolWeight (1/2) (e x i) = boolWeight (1/2) (x i)
    cases e x i <;> cases x i <;> norm_num [boolWeight]
  simpa only [eq] using eventWeight_preimage_equiv e (colorWeight (critical:ℝ)) E

theorem critical_involution (fin : U.Finite) {g : Config → Config} (inv : Involutive g)
    (loc : ∀ ω ν : Config, EqOn ω ν U → EqOn (g ω) (g ν) U)
    {E : Set Config} (read : ReadsSites U E) :
    (siteLaw critical).real (g ⁻¹' E) = (siteLaw critical).real E := by
  let : Fintype U := fin.fintype
  let f := fun x : U → Bool => readColors U (g (fillBits U x))
  have fill (ω : Config) : EqOn (fillBits U (readColors U ω)) ω U := by
    intro i hi
    simp [fillBits,readColors,hi]
  have invf : Involutive f := by
    intro x
    funext i
    have H := loc _ _ (fill (g (fillBits U x))) i.property
    rw [inv] at H
    exact H.trans (by simp [fillBits])
  have rd : ReadsSites U (g ⁻¹' E) :=
    fun x y h => read _ _ (fun i hi => loc x y (fun {j} hj => h j hj) hi)
  have eq : fillBits U ⁻¹' (g ⁻¹' E) = (invf.toPerm f) ⁻¹' (fillBits U ⁻¹' E) := by
    ext x
    exact read _ _ (fun i hi => (fill (g (fillBits U x)) hi).symm)
  rw [←Nolin.Gates.board_event critical rd,←Nolin.Gates.board_event critical read,
    eq,critical_permutation]

theorem reverseFree_price (fin : U.Finite) (ha : a ∈ U) (hb : b ∈ U)
    {E : Set Config} (read : ReadsSites U E) :
    (siteLaw critical).real (reverseFree U a b ⁻¹' E) = (siteLaw critical).real E :=
  critical_involution fin (reverseFree_involutive U a b) (fun _ _ => reverseFree_local ha hb) read

#print axioms reverseFree_price
end KiwiLean.R404.Triangular.Switch
