import KiwiLean.R412.LPAdaptiveRun
import KiwiLean.R412.AdaptiveTape

/-!
# R412: the adaptive LP solver with a fresh finite tape per restart

A draw can reject rather than producing a trial object. The first
accepted object with no returned separating row terminates the search.
Every separating row instead triggers the measured quadratic correction
with its original fixed fuel. A terminal state is absorbing.
-/

set_option autoImplicit false
namespace KiwiLean.R412.Adaptive.ExactLP

structure TrialKernel (Ω T : Type*) (m : ℕ) where
  A : ℕ
  meter : Point m → Point m × ℕ
  draw : Point m → Ω → Option T
  inspect : Point m → T → Option (Point m)

structure Progress (T : Type*) (m : ℕ) where
  x : Point m
  found : Option T
  charge : ℕ

namespace TrialKernel

variable {Ω T : Type*} {m n b C j : ℕ} (K : TrialKernel Ω T m)

def start : Progress T m :=
  let v := K.meter (fun _ => 0)
  ⟨v.1,none,v.2⟩

def advance (s : Progress T m) (t : T) : Option (Progress T m) :=
  match K.inspect s.x t with
  | none => some ⟨s.x,some t,s.charge⟩
  | some a =>
    let y := measuredCorrect K.meter K.A (target s.x a K.A) (inner m K.A) s.x
    y.1.map fun z => ⟨z,none,s.charge+y.2⟩

def step (s : Progress T m) (_ : ℕ) (u : Ω) : Option (Progress T m) :=
  match s.found with
  | none => (K.draw s.x u).bind (K.advance s)
  | some _ => some s

def run (w : Fin (outer m K.A) → Ω) :=
  PrivateGrid.evolve K.step K.start _ w

structure Sound (P : Point m → Prop) (lp : Point m → Point m)
    (w : Point m) (ok : Point m → T → Prop) (n b C : ℕ) : Prop where
  log : Ledger P lp K.meter n b K.A C
  witness : P w
  pass : ∀ x, P x → ∀ u t, K.draw x u = some t → K.inspect x t = none → ok x t
  cut : ∀ x, P x → ∀ t a, K.inspect x t = some a →
    Failed K.A x a w ∧ ∀ i, Short K.A (a i)

structure InRange (P : Point m → Prop) (w : Point m) (ok : Point m → T → Prop)
    (n b C : ℕ) (s : Progress T m) (j : ℕ) : Prop where
  pos : Position P n b K.A (j*inner m K.A) s.x
  bill : s.charge ≤ (j*inner m K.A+1)*C
  active : s.found = none → sq s.x w + j*(2*tolerance K.A) ≤ 16*m
  done : ∀ t, s.found = some t → ok s.x t

variable {K} {P : Point m → Prop} {lp : Point m → Point m}
  {w : Point m} {ok : Point m → T → Prop} {s : Progress T m}

theorem Sound.start_ok (H : K.Sound P lp w ok n b C) :
    K.InRange P w ok n b C K.start 0 := by
  obtain ⟨he,hc⟩ := H.log.count (fun _ => 0) (fun _ => Short.zero)
  have hy : P (lp (fun _ => 0)) := H.log.oracle.feasible _
  simp only [start,he]
  refine ⟨⟨hy,?_⟩,by simpa using hc,fun _ => ?_,fun _ h => by contradiction⟩
  · simpa [iterBound] using H.log.encoding (fun _ => 0)
  simpa using box_bound (H.log.oracle.bounded _ hy) (H.log.oracle.bounded _ H.witness)

lemma InRange.stay (H : K.Sound P lp w ok n b C)
    (hs : K.InRange P w ok n b C s j) {t : T} (ht : s.found = some t) :
    K.InRange P w ok n b C s (j+1) := by
  have hh : j * inner m K.A ≤ (j+1)*inner m K.A := Nat.mul_le_mul_right _ (by omega)
  exact ⟨hs.pos.raise H.log hh,hs.bill.trans (Nat.mul_le_mul_right _ (by omega)),
    fun h => by rw [ht] at h; contradiction,hs.done⟩

lemma InRange.accept (H : K.Sound P lp w ok n b C)
    (hs : K.InRange P w ok n b C s j) {t : T} (ht : ok s.x t) :
    K.InRange P w ok n b C ⟨s.x,some t,s.charge⟩ (j+1) := by
  have hh : j * inner m K.A ≤ (j+1)*inner m K.A := Nat.mul_le_mul_right _ (by omega)
  exact ⟨hs.pos.raise H.log hh,hs.bill.trans (Nat.mul_le_mul_right _ (by omega)),
    fun h => by contradiction,fun u h => Option.some.inj h ▸ ht⟩

#print axioms Sound.start_ok
end TrialKernel
end KiwiLean.R412.Adaptive.ExactLP
