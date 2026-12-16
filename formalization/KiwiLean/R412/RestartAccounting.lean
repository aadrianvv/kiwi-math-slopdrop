import KiwiLean.R412.RandomRestart

/-!
# R412: the adaptive work bound also applies to incorrect guesses

No true witness and no separator theorem are used here. Every returned
row need only have bounded encoding. Count even the last correction
when it runs out of fuel, rather than charging only successful calls.
-/

set_option autoImplicit false
namespace KiwiLean.R412.Adaptive.ExactLP.TrialKernel
open PrivateGrid

variable {Ω T : Type*} {m n b C j : ℕ} (K : TrialKernel Ω T m)

def inspected (s : Progress T m) (u : Ω) : ℕ :=
  match s.found with
  | some _ => 0
  | none =>
    match K.draw s.x u with
    | none => 0
    | some t =>
      match K.inspect s.x t with
      | none => 0
      | some a => (measuredCorrect K.meter K.A (target s.x a K.A) (inner m K.A) s.x).2

structure Safe (P : Point m → Prop) (n b C : ℕ) (s : Progress T m) (j : ℕ) : Prop where
  pos : Position P n b K.A (j*inner m K.A) s.x
  bill : s.charge ≤ (j*inner m K.A+1)*C

def Limited := ∀ y t a, K.inspect y t = some a → ∀ i, Short K.A (a i)

variable {K} {P : Point m → Prop} {lp : Point m → Point m}
  {s : Progress T m} (H : Ledger P lp K.meter n b K.A C) (hl : K.Limited)

include H in
lemma start_safe : K.Safe P n b C K.start 0 := by
  obtain ⟨he,hc⟩ := H.count (fun _ => 0) (fun _ => Short.zero)
  simp only [start,he]
  refine ⟨⟨H.oracle.feasible _,?_⟩,by simpa using hc⟩
  simpa [iterBound] using H.encoding (fun _ => 0)

include H hl in
theorem step_safe (hs : K.Safe P n b C s j) (hj : j < outer m K.A) (u : Ω) :
    s.charge + K.inspected s u ≤ ((j+1)*inner m K.A+1)*C ∧
    ∀ r, K.step s j u = some r → K.Safe P n b C r (j+1) := by
  have hh : j*inner m K.A ≤ (j+1)*inner m K.A := Nat.mul_le_mul_right _ (by omega)
  have hc := hs.bill.trans (Nat.mul_le_mul_right C (Nat.add_le_add_right hh 1))
  have hp := hs.pos.raise H hh
  rw [step,inspected]
  cases hx : s.found with
  | some t => exact ⟨hc,fun r h => Option.some.inj h ▸ (show K.Safe P n b C s (j+1) from ⟨hp,hc⟩)⟩
  | none =>
    cases ht : K.draw s.x u with
    | none => exact ⟨hc,fun _ h => by contradiction⟩
    | some t =>
      simp only [Option.bind,advance]
      cases he : K.inspect s.x t with
      | none =>
        refine ⟨hc,?_⟩
        intro r hr
        obtain rfl := Option.some.inj hr
        exact ⟨hp,hc⟩
      | some a =>
        have hr : j*inner m K.A + inner m K.A ≤ total m K.A := by
          rw [← Nat.succ_mul]
          exact Nat.mul_le_mul_right _ hj
        have hz := target_short (hs.pos.bits H (by omega)) (hl _ _ _ he)
        obtain ⟨heq,hcost,hpos⟩ := correct_charge H hs.pos hr hz
        have hc' := (Nat.add_le_add hs.bill hcost).trans_eq
          (show (j*inner m K.A+1)*C + inner m K.A*C = ((j+1)*inner m K.A+1)*C by ring)
        refine ⟨hc',?_⟩
        intro r hr
        obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp hr
        refine ⟨?_,hc'⟩
        rw [Nat.succ_mul]
        exact hpos _ (heq.symm.trans hv)

include H hl in
theorem prefix_safe (hj : j ≤ outer m K.A) {w : Fin j → Ω}
    (hs : evolve K.step K.start j w = some s) : K.Safe P n b C s j :=
  evolve_spec (R := K.Safe P n b C) (N := outer m K.A) (start_safe H)
    (fun _ _ he hr u => (step_safe H hl hr he u).2) hj hs

#print axioms step_safe
#print axioms prefix_safe
end KiwiLean.R412.Adaptive.ExactLP.TrialKernel
