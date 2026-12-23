import KiwiLean.R412.SearchCanonicalScript
import KiwiLean.R412.GuardMenu

/-! The selected ordered script's trace induces a full grid-test
equivalence: dimensional cutoff, measured costs, shielded preflight, and
ordinary overload all read the same data. The LP address count may vary. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 260000
namespace KiwiLean.R412.Perturbation.Exact.Menu
open Adaptive Bump.Exact Shifts.Exact
variable {X I E A A' L : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
  [Fintype A] [Fintype A'] {N m m' : ℕ} {n:E→ℕ}
  {Z : Menu X I E A} {Z' : Menu X I E A'} {j:A ≃ A'}

structure SameTests (Z : Menu X I E A) (Z' : Menu X I E A') (j : A ≃ A') : Prop where
  names : ∀ a,(Z.names a).SameTrialMenu (Z'.names (j a))
  widths : ∀ a,Z.width a=Z'.width (j a)
  label : Z.label=Z'.label
  delta : Z.Δ=Z'.Δ
  extras : Z.extras=Z'.extras

namespace SameTests
variable (s : SameTests Z Z' j) {Q : Tables X I L E N m n} {Q' : Tables X I L E N m' n}
  {M l k : ℕ} {r : Report X E M m} {r' : Report X E M m'}
  (b : Q.b=Q'.b) (K : Q.K=Q'.K) (lab : Q.labels=Q'.labels)
  (d : r.d=r'.d) (sig : r.S=r'.S)

include s b K in
theorem ceiling (M l : ℕ) : Z.ceilingQ Q M l=Z'.ceilingQ Q' M l := by
  simp only [ceilingQ,Fintype.card_congr j,s.extras,b,s.delta,K]

include s b K lab d sig in
theorem bins (aux : Finset X) (l : ℕ) :
    (Z.bins Q aux r l).SameGuard (Z'.bins Q' aux r' l) j := by
  refine ⟨j.surjective,?_,?_,s.ceiling b K _ _,d,?_,s.widths,?_,?_⟩
  · simp only [Menu.bins,b,s.delta]
  · simp only [Menu.bins,b,s.delta,K]
  · intro a; simp only [Menu.bins,s.widths,s.label,lab,d]
  · intro a; change (∀ f,0 ≤ ((Z.names a).cuts r.S).cost f) ↔ _
    rw [sig];exact (s.names a).costs _
  intro l' M' k' c σ a x y
  change (Z.names a).sharingSafe r.S aux _ r.d c (Z.width a) σ x y=_
  rw [sig,d,s.widths]
  exact ((s.names a).shield _ _ _ _ _ _ _ _ _ _ _ _).trans (by simp only [Menu.bins,b,s.delta];rfl)

include s b K lab d sig in
theorem fails (c : Paint X l M) (σ : Slots X E l M → Fin k) :
    Z.fails Q r c σ=Z'.fails Q' r' c σ := by
  let W := (Z'.bins Q' ∅ r' l).w
  have hw (a : A) : (Z.bins Q ∅ r l).w a = W (j a) := (s.bins b K lab d sig ∅ l).weight a
  change «over» (Z.bins Q ∅ r l).w (fun a => (Z.names a).sharing r.S r.d c (Z.width a))
    (Z.ceilingQ Q M l) σ =
    «over» W (fun a => (Z'.names a).sharing r'.S r'.d c (Z'.width a)) (Z'.ceilingQ Q' M l) σ
  have sums (a : A) (x : X) :
      bill ((Z.bins Q ∅ r l).w a) ((Z.names a).sharing r.S r.d c (Z.width a)) σ x =
      bill (W (j a)) ((Z'.names (j a)).sharing r'.S r'.d c (Z'.width (j a))) σ x := by
    rw [hw,sig,d,s.widths]; apply Finset.sum_congr rfl
    intro z _;rw [(s.names a).display.ordinary]
  apply Bool.eq_iff_iff.mpr
  simp only [Perturbation.Exact.over,decide_eq_true_iff,sums,s.ceiling b K]
  constructor
  · rintro ⟨a,x,hh⟩;exact ⟨j a,x,hh⟩
  rintro ⟨a,x,hh⟩;exact ⟨j.symm a,x,by simpa using hh⟩

#print axioms bins
#print axioms fails
end SameTests
end KiwiLean.R412.Perturbation.Exact.Menu
