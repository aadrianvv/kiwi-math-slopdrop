import KiwiLean.S0005.AxisCompensation
import KiwiLean.S0005.ModeDerivation

/-! S0005. Derive the three scalar moment identities by applying the
generator to products of compensated observables. -/
noncomputable section
namespace KiwiLean.S0005
open MeasureTheory
set_option autoImplicit false

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

namespace Expect
variable {f g l : Ω → ℂ} {a b c : ℂ}

theorem minus (x : Expect μ f a) (y : Expect μ g b) :
    Expect μ (fun ω => f ω - g ω) (a-b) :=
  ⟨x.int.sub y.int,(integral_sub x.int y.int).trans (by rw [x.eq,y.eq])⟩

theorem over (x : Expect μ f a) (c : ℂ) : Expect μ (fun ω => f ω / c) (a/c) := by
  simp only [div_eq_mul_inv]
  exact ⟨x.int.mul_const c⁻¹,(integral_mul_const _ _).trans (by rw [x.eq])⟩

theorem congr (x : Expect μ f a) (e : ∀ ω, f ω = g ω) : Expect μ g a :=
  funext e ▸ x

theorem lap (x : Expect μ f a) (y : Expect μ g b) (z : Expect μ l c) (d : ℕ) (i : Mode) :
    Expect μ (fun ω => Axis.lap d i (f ω) (g ω) (l ω)) (Axis.lap d i a b c) :=
  (((x.times _).minus (y.times _)).minus (z.times _)).over _

theorem grad (x : Expect μ f a) (y : Expect μ g b) (i j : Mode) :
    Expect μ (fun ω => Axis.grad i j (f ω) (g ω)) (Axis.grad i j a b) :=
  (x.times _).minus (y.times _)

theorem mixed (x : Expect μ f a) (y : Expect μ g b) (i j : Mode) :
    Expect μ (fun ω => Axis.mixed i j (f ω) (g ω)) (Axis.mixed i j a b) :=
  (x.grad y i j).over _

theorem link (x : Expect μ f a) (y : Expect μ g b) (i j : Mode) :
    Expect μ (fun ω => Axis.link i j (f ω) (g ω)) (Axis.link i j a b) :=
  (x.grad y i j).over _

end Expect

namespace Axis.RawDynkin
open KiwiLean.S0005.Axis.Jet

variable {o : Data Ω} {d : ℕ} (h : RawDynkin μ o d)
include h

theorem compare {x : Ω → Axis.Jet} {f g : Ω → ℂ} {c e : ℂ}
    (v : Valid o d x) (l : Expect μ f c) (r : Expect μ g e)
    (u : ∀ ω, o.R ω ≠ 0 → (x ω).drift = g ω - f ω) : c = e := by
  have b : Expect μ (fun ω => (x ω).drift) 0 :=
    ⟨(h.centered v).1,(h.centered v).2⟩
  have a := (b.plus l).uniq r (h.nonzero.mono (fun ω nz => by dsimp only; rw [u ω nz,sub_add_cancel]))
  rwa [zero_add] at a

variable [IsProbabilityMeasure μ]

theorem mean (t : Test) (a : Mode) : Expect μ (o.endpoint t a) (o.mean μ t a) :=
  ⟨(h.terminal t a).integrable (by norm_num),rfl⟩
theorem first (t : Test) (a i : Mode) :
    Expect μ (fun ω => o.endpoint t a ω * o.M d i ω) (o.first μ d t a i) :=
  ⟨((h.terminal t a).mono_exponent (by norm_num : (2:ENNReal) ≤ 4)).integrable_mul
    ((h.M_mem d i).mono_exponent (by norm_num : (2:ENNReal) ≤ 4)),rfl⟩
theorem second (t : Test) (a i j : Mode) :
    Expect μ (fun ω => o.endpoint t a ω * o.M d i ω * o.M d j ω) (o.second μ d t a i j) :=
  ⟨h.second_int ..,rfl⟩
theorem pair (i j k l : Mode) :
    Expect μ (fun ω => o.residual d i j ω * o.residual d k l ω) (o.pair μ d i j k l) :=
  ⟨(h.residual_mem d i j).integrable_mul (h.residual_mem d k l),rfl⟩

theorem term (i j k l : Mode) :
    Expect μ (fun ω => link i k (o.A (i.join k) ω) (o.endpoint .belt (i.join k) ω) *
      o.M d j ω * o.M d l ω) (o.linkTerm μ d i j k l) := by
  apply (((h.second ..).link (h.second ..)) i k).congr
  intro ω
  rw [Data.endpoint_one]
  unfold link grad
  ring

theorem mixed_term (a i j : Mode) :
    Expect μ (fun ω => mixed a i (o.A (a.join i) ω) (o.endpoint .belt (a.join i) ω) *
      o.M d j ω) (mixed a i (o.first μ d .one (a.join i) j) (o.first μ d .belt (a.join i) j)) := by
  apply (((h.first ..).mixed (h.first ..)) a i).congr
  intro ω
  rw [Data.endpoint_one]
  unfold mixed grad
  ring

theorem lap_term (a i j : Mode) :
    Expect μ (fun ω => lap d a (o.A a ω) (o.endpoint .axis a ω) (o.endpoint .belt a ω) *
      o.M d i ω * o.M d j ω)
      (lap d a (o.second μ d .one a i j) (o.second μ d .axis a i j)
        (o.second μ d .belt a i j)) := by
  apply ((h.second ..).lap (h.second ..) (h.second ..) d a).congr
  intro ω
  rw [Data.endpoint_one]
  unfold lap
  ring

theorem mean_term (a i j : Mode) :
    Expect μ (fun ω => o.A a.up ω *
      link i j (o.A (i.join j) ω) (o.endpoint .belt (i.join j) ω))
      (link i j (o.mean μ .one (a.up.plus (i.join j)))
        (o.mean μ .belt (a.up.plus (i.join j)))) := by
  apply ((h.mean ..).link (h.mean ..) i j).congr
  intro ω
  rw [←o.endpoint_mul .one _ a.up,←o.endpoint_mul .belt _ a.up,Data.endpoint_one]
  unfold link grad
  ring

theorem moments : Axis.Moments μ o d where
  toRegular := h.toRegular
  base i j := by
    refine h.compare ((valid_C o d i).times_valid (valid_C o d j))
      ((h.second ..).times _) ((h.mean ..).link (h.mean ..) i j) ?_
    intro ω nz
    rw [times,cross_CC _ _ _ _ _ nz]
    simp only [Data.endpoint_one,Data.A_unit,C]
    ring
  two a i j := by
    refine h.compare ((valid_X o d a).times_valid ((valid_C o d i).times_valid (valid_C o d j)))
      ((h.second ..).times _) ((((h.lap_term ..).plus (h.mixed_term ..)).plus
        (h.mixed_term ..)).plus (h.mean_term ..)) ?_
    intro ω nz
    rw [times,cross_XCC _ _ _ _ _ _ nz]
    simp only [times,cross_CC _ _ _ _ _ nz]
    simp only [C,X,Data.endpoint_one]
    ring
  four i j k l := by
    refine h.compare ((valid_P o d i j).times_valid (valid_P o d k l))
      ((h.pair ..).times _)
      ((((h.term ..).plus (h.term ..)).plus (h.term ..)).plus (h.term ..)) ?_
    intro ω nz
    rw [times,cross_PP _ _ _ _ _ _ _ nz]
    simp only [P]
    ring

end Axis.RawDynkin
#print axioms Axis.RawDynkin.moments
end KiwiLean.S0005
