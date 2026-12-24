import KiwiLean.R418.PointwisePermutationClosure

/-! Two genuine singleton transports, with the second fixing the first target, suffice to
realise an isolated point transposition in a closed group. The arbitrary finite exceptional
set is included among the already fixed test sites. -/
namespace KiwiLean.R418
open Finset
variable {α:Type*} [DecidableEq α]

/-- If all points outside D and B share one orbit after D is fixed, every individual
transposition of points outside B belongs to the closed group, even when B is nonempty. -/
theorem point_swap_of_generic_transports (G:Subgroup (Equiv.Perm α)) (close:finiteAgreementClosure G=G) (B:Finset α)
    (generic:∀D:Finset α,∀x∉D, x∉B→∀y∉D,y∉B→∃g:G,(∀t∈D,g.val t=t) ∧ g.val x=y)
    {x y:α} (xb:x∉B) (yb:y∉B) : Equiv.swap x y∈G := by
  by_cases eq:x=y
  · subst y; rw [Equiv.swap_self]; exact G.one_mem
  apply (show finiteAgreementClosure G≤G from close.le)
  intro S
  let T:=(S∪B)\({x,y}:Finset α)
  have xf:x∉T:=fun h=>(mem_sdiff.mp h).2 (mem_insert_self _ _)
  have yf:y∉T:=fun h=>(mem_sdiff.mp h).2 (mem_insert_of_mem (mem_singleton_self _))
  have bt:B⊆T:=by
    intro b hb
    apply mem_sdiff.mpr ⟨mem_union_right _ hb,?_⟩
    simp only [mem_insert,mem_singleton]
    exact fun h=>h.elim (fun h=>xb (h ▸ hb)) (fun h=>yb (h ▸ hb))
  obtain ⟨g,fg,move⟩:=generic T x xf xb y yf yb
  have tne:g.val y≠y:=fun h=>eq (g.val.injective (move.trans h.symm))
  have tf:g.val y∉T:=by
    intro ht
    have same:=g.val.injective (fg _ ht)
    exact yf (same ▸ ht)
  let U:=insert y T
  have xi:x∉U:=fun h=>(mem_insert.mp h).elim eq xf
  have ti:g.val y∉U:=fun h=>(mem_insert.mp h).elim tne tf
  obtain ⟨k,fk,finish⟩:=generic U (g.val y) ti (fun h=>tf (bt h)) x xi xb
  let p:=k*g
  refine ⟨p.val,p.property,?_⟩
  intro t ht
  by_cases left:t=x
  · subst t
    change k.val (g.val x)=Equiv.swap x y x
    rw [move,Equiv.swap_apply_left]
    exact fk _ (mem_insert_self _ _)
  by_cases right:t=y
  · subst t
    exact finish.trans (Equiv.swap_apply_right _ _).symm
  have tt:t∈T:=mem_sdiff.mpr ⟨mem_union_left _ ht,by simpa only [mem_insert,mem_singleton,not_or] using And.intro left right⟩
  change k.val (g.val t)=Equiv.swap x y t
  rw [fg _ tt,Equiv.swap_apply_of_ne_of_ne left right]
  exact fk _ (mem_insert_of_mem tt)

#print axioms point_swap_of_generic_transports
end KiwiLean.R418
