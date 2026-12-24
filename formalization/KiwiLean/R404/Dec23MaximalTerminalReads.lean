import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
/-! An ordinary connectivity oracle tells which collections of terminals
are hit by a single macroscopic component. This is a downward-closed
family, so nested or duplicate signatures are hidden. The true two-sign
error bound makes those collisions harmless for positive area bands. -/
noncomputable section
namespace KiwiLean.R404.TerminalArea
open Finset
open scoped BigOperators Classical
variable {α β:Type*} [Fintype β]

def Hits (A:Finset α)(sig:α→Finset β)(S:Finset β):Prop:=∃a∈A,S⊆sig a

def MaxHits (A:Finset α)(sig:α→Finset β)(S:Finset β):Prop:=
  Hits A sig S ∧ ∀T:Finset β, Hits A sig T → S⊆T → T⊆S

def readSignatures (A:Finset α)(sig:α→Finset β)(proxy:Finset β→ℝ)(t:ℝ):Finset (Finset β):=
  univ.powerset.filter fun S=>MaxHits A sig S ∧ t≤proxy S

/-- Above twice the uniform area cost, the maximal terminal signatures are
exactly the observable-mass-selected physical objects; distinct selected
objects have distinct signatures. Their number need not be supplied. -/
theorem recover_terminal_signatures (A:Finset α)(sig:α→Finset β)(area:α→ℝ)(proxy:Finset β→ℝ)
    {e t:ℝ}(gap:2*e<t)
    (close:∀a∈A,|area a-proxy (sig a)|≤e)
    (shadow:∀a∈A,∀b∈A,a≠b→sig a⊆sig b→area a≤e):
    readSignatures A sig proxy t=(A.filter fun a=>t≤proxy (sig a)).image sig ∧
      Set.InjOn sig ((A.filter fun a=>t≤proxy (sig a)):Set α):=by
  classical
  have above {a:α}(ha:a∈A)(good:t≤proxy (sig a)):e<area a:=by
    linarith only [(abs_le.mp (close a ha)).1,gap,good]
  have owner {a b:α}(ha:a∈A)(hb:b∈A)(good:t≤proxy (sig a))(le:sig a⊆sig b):a=b:=by
    by_contra neq
    exact (above ha good).not_ge (shadow a ha b hb neq le)
  constructor
  · ext S
    simp only [readSignatures,mem_filter,mem_powerset,subset_univ,true_and,mem_image]
    constructor
    · rintro ⟨⟨⟨a,ha,sa⟩,maximal⟩,good⟩
      have as:sig a⊆S:=maximal _ ⟨a,ha,Subset.rfl⟩ sa
      have eq:=Subset.antisymm as sa
      exact ⟨a,⟨ha,eq.symm ▸ good⟩,eq⟩
    · rintro ⟨a,⟨ha,good⟩,rfl⟩
      refine ⟨⟨⟨a,ha,Subset.rfl⟩,?_⟩,good⟩
      rintro T ⟨b,hb,bt⟩ at'
      have e:=owner ha hb good (at'.trans bt)
      rwa [e]
  · intro a ha b hb eq
    exact owner (mem_filter.mp ha).1 (mem_filter.mp hb).1 (mem_filter.mp ha).2 (le_of_eq eq)

/-- In particular, summing any ordinary statistic of a selected signature
does not lose or double-count a component. The right side no longer uses
an ordering or matching of the individual components. -/
theorem sum_from_terminal_reads (A:Finset α)(sig:α→Finset β)(area:α→ℝ)(proxy:Finset β→ℝ)
    {e t:ℝ}(gap:2*e<t)(close:∀a∈A,|area a-proxy (sig a)|≤e)
    (shadow:∀a∈A,∀b∈A,a≠b→sig a⊆sig b→area a≤e) (f:Finset β→ℝ):
    ∑a∈A.filter (fun a=>t≤proxy (sig a)),f (sig a) = ∑S∈readSignatures A sig proxy t,f S:=by
  obtain ⟨E,J⟩:=recover_terminal_signatures A sig area proxy gap close shadow
  rw [E,Finset.sum_image (fun a ha b hb e=>J ha hb e)]

#print axioms recover_terminal_signatures
#print axioms sum_from_terminal_reads
end KiwiLean.R404.TerminalArea
end
