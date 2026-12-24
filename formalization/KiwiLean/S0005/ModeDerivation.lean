import KiwiLean.S0005.ModeCompensation

/-! S0005. The three moment identities from the generator rule on
ordinary occupation monomials. -/
noncomputable section
namespace KiwiLean.S0005
open MeasureTheory Jet
set_option autoImplicit false

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {o : Observations Ω}

structure Expect (μ : Measure Ω) (f : Ω → ℂ) (c : ℂ) : Prop where
  int : Integrable f μ
  eq : (∫ ω, f ω ∂μ) = c

namespace Expect
variable {f g : Ω → ℂ} {c d : ℂ}

theorem plus (h : Expect μ f c) (k : Expect μ g d) : Expect μ (fun ω => f ω + g ω) (c+d) :=
  ⟨h.int.add k.int,(integral_add h.int k.int).trans (by rw [h.eq,k.eq])⟩

theorem times (h : Expect μ f c) (e : ℂ) : Expect μ (fun ω => e*f ω) (e*c) :=
  ⟨h.int.const_mul e,(integral_const_mul e _).trans (by rw [h.eq])⟩

theorem uniq (h : Expect μ f c) (k : Expect μ g d) (e : f =ᵐ[μ] g) : c = d :=
  h.eq.symm.trans ((integral_congr_ae e).trans k.eq)

end Expect

namespace RawDynkin
variable (h : RawDynkin μ o)
include h

theorem compare {x : Ω → Jet} {f g : Ω → ℂ} {c d : ℂ}
    (v : Valid o x) (l : Expect μ f c) (r : Expect μ g d)
    (e : ∀ ω, o.Z ω ≠ 0 → (x ω).drift = g ω - f ω) : c = d := by
  have b : Expect μ (fun ω => (x ω).drift) 0 :=
    ⟨(h.centered v).1,(h.centered v).2⟩
  have a := (b.plus l).uniq r (h.nonzero.mono (fun ω nz => by dsimp only; rw [e ω nz,sub_add_cancel]))
  rwa [zero_add] at a

variable [IsProbabilityMeasure μ]

theorem mean (a : Mode) : Expect μ (o.A a) (o.mean μ a) :=
  ⟨(h.terminal a).integrable (by norm_num),rfl⟩
theorem first (a i : Mode) : Expect μ (fun ω => o.A a ω * o.M i ω) (o.first μ a i) :=
  ⟨((h.terminal a).mono_exponent (by norm_num : (2:ENNReal) ≤ 4)).integrable_mul
    ((h.M_mem i).mono_exponent (by norm_num : (2:ENNReal) ≤ 4)),rfl⟩
theorem second (a i j : Mode) :
    Expect μ (fun ω => o.A a ω * o.M i ω * o.M j ω) (o.second μ a i j) :=
  ⟨h.second_int ..,rfl⟩
theorem pair (i j k l : Mode) :
    Expect μ (fun ω => o.residual i j ω * o.residual k l ω) (o.pair μ i j k l) :=
  ⟨(h.residual_mem i j).integrable_mul (h.residual_mem k l),rfl⟩
theorem term (i j k l : Mode) :
    Expect μ (fun ω => i.link k * (o.A (i.join k) ω * o.M j ω * o.M l ω))
      (o.linkTerm μ i j k l) :=
  (h.second ..).times _

theorem moments : DynkinMoments μ o where
  toRegular := h.toRegular
  base i j := by
    refine h.compare ((valid_C o i).times_valid (valid_C o j))
      ((h.second ..).times _) ((h.mean _).times _) ?_
    intro ω nz
    rw [times,cross_CC _ _ _ _ nz,show o.A Mode.unit ω = 1 from Mode.unit_H _]
    simp only [C]
    ring
  two a i j := by
    refine h.compare ((valid_X o a).times_valid ((valid_C o i).times_valid (valid_C o j)))
      ((h.second ..).times _) (((((h.second ..).times _).plus
        ((h.first ..).times _)).plus ((h.first ..).times _)).plus ((h.mean _).times _)) ?_
    intro ω nz
    have e : o.A (a.up.plus (i.join j)) ω = o.A a.up ω * o.A (i.join j) ω :=
      (a.up.H_mul (i.join j) nz).symm
    rw [times,cross_XCC _ _ _ _ _ nz,e]
    simp only [times,cross_CC _ _ _ _ nz]
    simp only [C,X]
    ring
  four i j k l := by
    refine h.compare ((valid_P o i j).times_valid (valid_P o k l))
      ((h.pair ..).times _)
      ((((h.term ..).plus (h.term ..)).plus (h.term ..)).plus (h.term ..)) ?_
    intro ω nz
    rw [times,cross_PP _ _ _ _ _ _ nz]
    simp only [P]
    ring

end RawDynkin

#print axioms RawDynkin.moments
end KiwiLean.S0005
