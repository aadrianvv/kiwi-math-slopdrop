import KiwiLean.R412.GuardRound
import KiwiLean.R412.PrintedProgram
import KiwiLean.R412.PriceCheck

/-!
# R412: the end-to-end attempt on explicit tables

Produce the layout on this tape and return it only if its
topology, integral lengths and source distances all pass.
The verifier has no retry branch: a rejected embedding is not
a reason to request more randomness.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 600000
namespace KiwiLean.R412.Perturbation.Exact.Blueprint
open Adaptive Adaptive.ExactLP Bump Bump.Exact PrivateGrid Routing
open Stretch.Cone.Run Routing.Scheme.Catalogue.Junctions

variable {X I E A F Λ L ι V : Type*} {Y Z : Type}
    [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E] [Fintype Λ]
    [Fintype ι] [DecidableEq ι] [Fintype F] [DecidableEq F] [Fintype Y] [DecidableEq Y]
    [Fintype Z] [DecidableEq Z] [Fintype V] [DecidableEq V]
    {j M N m l k T t : ℕ} {n : E → ℕ}
    (J : Blueprint X E A F Z) (W : Menu X I E Λ) (B : Tables X I L E N m n)
    (P : System ι m) (o : List ι) (b : ℕ) (x : X) (aux : Finset X)
    (D : Diagram Y F) (v : Y → X ⊕ Z) (g : Adj V) (f : V → X ⊕ Z)

def examine (a : Accepted X E M m l k) :=
  let Z₀ := J.result W B a
  (Z₀.verify D v g f (Fintype.card X)).map fun q => (Z₀,q)

def submit (hm : 0 < M) (u : Supply X E M N m l k T t) : Guarded (Frame (X ⊕ Z) F × ℚ) :=
  (W.guarded B P o b x aux hm u).map fun y => y.bind (J.examine W B D v g f)

theorem submit_none (hm : 0 < M) (u : Supply X E M N m l k T t) :
    J.submit W B P o b x aux D v g f hm u = none ↔ W.guarded B P o b x aux hm u = none :=
  Option.map_eq_none_iff

theorem submit_score (hm : 0 < M) (u : Supply X E M N m l k T t) {q : ℚ} {S : Frame (X ⊕ Z) F}
    (h : J.submit W B P o b x aux D v g f hm u = some (some (S,q))) :
    S.verify D v g f (Fintype.card X) = some q := by
  obtain ⟨_,_,he⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨a,_,hh⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨_,hz,hz'⟩ := Option.map_eq_some_iff.mp hh
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hz'
  exact hz

theorem submit_retry [Nonempty E] [NeZero k]
    (he : ∀ i, (W.names i).Legal) (hv : ∀ y, y ∈ B.vertices)
    (hm : 0 < 4096*j) (hj : 1 ≤ j) (hn : 2*Fintype.card X ≤ 2^j) (ht : 2*(l+4) ≤ t)
    (hT : RandomClock.attempts (Fintype.card X) (4096*j) N m ≤ T) :
    let bad := fun u : Supply X E (4096*j) N m l k T t => J.submit W B P o b x aux D v g f hm u = none
    prob bad ≤ 7/8 ∧ ∃ c : ℝ, HasSum (rejectPrefix bad) c ∧ c ≤ 8 := by
  simp only [submit_none]
  exact W.guarded_retry B P o b x aux he hv hm hj hn ht hT

theorem submit_sound {V₀ E₀ : Type*} [Fintype E₀] [DecidableEq E₀] {H : Diagram V₀ E₀}
    {S : H.Split Y} {r : S.Gap → Bool} (L₀ : Blueprint X E A S.Gap Z)
    {G : SimpleGraph V} (hg : Represents g G) (hc : G.Connected)
    (hm : 0 < M) (u : Supply X E M N m l k T t)
    {T₀ : Frame (X ⊕ Z) S.Gap} {q : ℚ}
    (h : L₀.submit W B P o b x aux (S.diagram.turn r) v g f hm u = some (some (T₀,q))) :
    0 ≤ q ∧ T₀.Fees (Fintype.card X) ∧ Certified H G f q T₀ :=
  Frame.verify_sound v f _ hg hc (L₀.submit_score W B P o b x aux _ v g f hm u h)

#print axioms submit_retry
#print axioms submit_sound
end KiwiLean.R412.Perturbation.Exact.Blueprint
