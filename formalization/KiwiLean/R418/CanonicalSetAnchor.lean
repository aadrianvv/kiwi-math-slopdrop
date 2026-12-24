import KiwiLean.R418.UniqueIndiscernibleAnchor
import KiwiLean.R418.StableSetContacts
import Mathlib.Basic.Denumerable

/-! The canonical real address on every countably infinite totally indiscernible
set in the stable finite-rate residual. A parameter in genuine contact has a *unique*
site restoring all finite unordered orbit tests, and its stabilizer fixes that site
whenever it preserves the supporting set. -/
namespace KiwiLean.R418.CanonicalLayers
open Finset Filter StronglyMinimalAction
universe u
variable {α:Type u}

theorem unique_anchor_of_breaking [Infinite α] [DecidableEq α] (G:Subgroup (Equiv.Perm α))
    (oligo:∀n,Finite (TupleOrbits G α n)) (low:liminf (rootRate (tupleOrbitSeq G α)) atTop≠⊤)
    (st:TheoryStableByOrder (actionLanguage G) ((actionLanguage G).completeTheory α))
    (A:Set α) [Infinite A] [Countable A] (D:Finset α) (ind:SetIndiscernible G A D)
    (y:α) (bad:¬SetIndiscernible G A (insert y D)):
    ∃!a:A,DeleteRestores G A (insert y D) a := by
  classical
  let : Denumerable A:=(nonempty_denumerable A).some
  let e:ℤ≃A:=(Denumerable.eqv ℤ).trans (Denumerable.eqv A).symm
  let I:ℤ→α:=Subtype.val∘e
  have ord:OrbitIndiscernibleOn G I Set.univ D:=fun n p q _ _=>ind n (p.toEmbedding.trans e.toEmbedding) (q.toEmbedding.trans e.toEmbedding)
  obtain ⟨v,use⟩:=single_deletion_for_unordered_words G oligo low st D I ord y
  have unpack {n} (p q:Fin n↪A) (hp:∀i,some (e.symm (p i))≠v) (hq:∀j,some (e.symm (q j))≠v):
      MatchOrbit G (insert y D) (Subtype.val∘p) (Subtype.val∘q):=by
    let pp:Fin n↪{t:ℤ // some t≠v}:=⟨fun i=>⟨e.symm (p i),hp i⟩,fun i j h=>p.injective (e.symm.injective (congrArg Subtype.val h))⟩
    let qq:Fin n↪{t:ℤ // some t≠v}:=⟨fun i=>⟨e.symm (q i),hq i⟩,fun i j h=>q.injective (e.symm.injective (congrArg Subtype.val h))⟩
    obtain ⟨g,hg,fg,move⟩:=use n pp qq
    refine ⟨g,hg,fg,fun i=>?_⟩
    have ch:=move i
    change g (e (e.symm (p i))).val=(e (e.symm (q i))).val at ch
    change g (p i).val=(q i).val
    simpa only [e.apply_symm_apply] using ch
  cases v with
  | none => exact (bad (fun _ p q=>unpack p q (fun _=>nofun) (fun _=>nofun))).elim
  | some z =>
    have repairs:DeleteRestores G A (insert y D) (e z):=fun _ p q hp hq=>unpack p q
      (fun i h=>hp i (e.symm_apply_eq.mp (Option.some.inj h)))
      (fun i h=>hq i (e.symm_apply_eq.mp (Option.some.inj h)))
    exact ⟨e z,repairs,fun a ha=>finite_rate_unique_indiscernible_anchor G oligo low A D ind y bad ha repairs⟩

private theorem restore_transport (G:Subgroup (Equiv.Perm α)) (A:Set α) (D:Finset α) (g:G)
    (fg:Fixes G D g) (e:Equiv.Perm A) (agree:∀t:A,g.val t.val=(e t).val) {a:A}
    (restore:DeleteRestores G A D a):DeleteRestores G A D (e a) := by
  intro n p q hp hq
  let b:=p.trans e.symm.toEmbedding; let c:=q.trans e.symm.toEmbedding
  have bv (i:Fin n):b i≠a:=fun h=>hp i (e.symm_apply_eq.mp h)
  have cv (i:Fin n):c i≠a:=fun h=>hq i (e.symm_apply_eq.mp h)
  obtain ⟨h,hh,fh,mv⟩:=restore n b c bv cv
  let t:G:=⟨h,hh⟩
  have rg (x:A):g.val (e.symm x).val=x.val:=(agree _).trans (congrArg Subtype.val (e.apply_symm_apply _))
  refine ⟨(g*t*g⁻¹).val,(g*t*g⁻¹).property,fixes_mul G (fixes_mul G fg fh) (fixes_inv G fg),fun i=>?_⟩
  change g.val (h (g.val.symm (p i).val))=(q i).val
  have eq:g.val.symm (p i).val=(b i).val:=g.val.symm_apply_eq.mpr (rg (p i)).symm
  rw [eq]; exact (congrArg g.val (mv i)).trans (rg (q i))

/-- If the contacted set itself is preserved over D and y, the unique restored
site is in the actual pointwise *definable* closure of (D,y), not just algebraic. -/
theorem real_anchor_fixed_on_invariant_set [Infinite α] [DecidableEq α] (G:Subgroup (Equiv.Perm α))
    (oligo:∀n,Finite (TupleOrbits G α n)) (low:liminf (rootRate (tupleOrbitSeq G α)) atTop≠⊤)
    (st:TheoryStableByOrder (actionLanguage G) ((actionLanguage G).completeTheory α))
    (A:Set α) [Infinite A] [Countable A] (D:Finset α) (ind:SetIndiscernible G A D)
    (y:α) (bad:¬SetIndiscernible G A (insert y D))
    (pres:∀g:G,Fixes G (insert y D) g → ∀x:α,x∈A ↔ g.val x∈A):
    ∃a:A,DeleteRestores G A (insert y D) a ∧ ∀g:G,Fixes G (insert y D) g → g.val a.val=a.val := by
  obtain ⟨a,yes,unique⟩:=unique_anchor_of_breaking G oligo low st A D ind y bad
  refine ⟨a,yes,fun g fg=>?_⟩
  let e:A≃A:=g.val.subtypeEquiv (pres g fg)
  have eq:=unique (e a) (restore_transport G A (insert y D) g fg e (fun _=>rfl) yes)
  exact congrArg Subtype.val eq

#print axioms unique_anchor_of_breaking
#print axioms real_anchor_fixed_on_invariant_set
end KiwiLean.R418.CanonicalLayers
