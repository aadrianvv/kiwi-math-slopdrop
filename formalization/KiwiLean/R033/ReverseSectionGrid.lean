import KiwiLean.R033.GaussianTighten
import KiwiLean.R033.ContinuumMargin

/-! A physical window need not be reflection invariant: join the compact and
semi-infinite outgoing restrictions on the *same* Gaussian space by positive
association, without factoring them or dropping any continuous test. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.Gauss
open scoped ENNReal Topology ProbabilityTheory

theorem window_join_two_caps {a b:ℝ}(ab:a<b)(Q:PathLaw (windowKernel a b))
    (t u v k f g:ℕ→ℝ):
    let E:=fun (w h:ℕ→ℝ)=>{z|∀i,Q.X (w i) z≤h i}
    Q.μ.real (E t k)*Q.μ.real (E u f∩E v g)≤Q.μ.real (E t k∩(E u f∩E v g)):=by
  let e:=fun (w h:ℕ→ℝ)=>{z|∀i,Q.X (w i) z≤h i}
  let y:ℕ⊕ℕ→ℝ:=Sum.elim u v
  let c:ℕ⊕ℕ→ℝ:=Sum.elim f g
  have eq:{z|∀i,Q.X (y i) z≤c i}=e u f∩e v g:=by
    ext z;constructor
    · intro h;exact ⟨fun i=>h (.inl i),fun j=>h (.inr j)⟩
    · intro h i;cases i with
      | inl i=>exact h.1 i
      | inr j=>exact h.2 j
  have A:=KiwiLean.R007.Gaussian.countable_association Q.gaussian Q.meas Q.mean
    (window_cov_nonneg ab Q) t y k c
  rw [eq] at A
  exact A
#print axioms window_join_two_caps
end KiwiLean.R033
