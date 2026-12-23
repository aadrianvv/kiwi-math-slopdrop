import KiwiLean.R404.Dec23VertexMenger
/-! One-site changes of k disjoint paths. An actual changed k-path test
gives a single ordinary connectivity pivotal with at most k-1 other
occupied vertices declared unavailable. For two paths this is at most one
defect, irrespective of how close the paths are or how often they meet
alternative routes. -/
noncomputable section
namespace KiwiLean.R404.VertexMenger
open Set Function Relation
open scoped Classical

def gated {V:Type*}(E:V→V→Prop)(U:Set V)(x y:V):Prop:=x∈U ∧ y∈U ∧ E x y

theorem used_open {V:Type*}{E:V→V→Prop}{A B U:Set V}
    (P:Track (gated E U) (A∩U) (B∩U)):P.used⊆U:=by
  rintro x ⟨n,ln,rfl⟩
  induction n with
  | zero=>exact P.first.2
  | succ n ih=>
    rcases P.step n (by omega) with e|e
    · exact e ▸ ih (by omega)
    · exact e.2.1

def avoidTrack {V:Type*}(E:V→V→Prop)(A B U:Set V)(Z:Finset V):Prop:=
  ∃P:Track (gated E U) (A∩U) (B∩U),Disjoint P.used (Z:Set V)

/-- The genuine k-path test cannot be killed by fewer than k site
deletions; with the Hall implication this gives finite vertex Menger. -/
theorem avoids_small {V:Type*}{E:V→V→Prop}{A B:Set V}{k:ℕ}(pack:Packs k E A B):
    survives k E A B:=by
  classical
  obtain ⟨P,dis⟩:=pack
  intro Z zl
  by_contra! h
  have meet (i:Fin k):∃x:↥Z,x.val∈(P i).used:=by
    by_contra! miss
    apply h (P i)
    exact Set.disjoint_left.mpr (fun x hx inZ=>miss ⟨x,inZ⟩ hx)
  choose hit ok using meet
  have inj:Injective hit:=by
    intro i j eq
    by_contra ne
    exact Set.disjoint_left.mp (dis ne) (ok i) (by rw [eq];exact ok j)
  have size:=Fintype.card_le_of_injective hit inj
  simp only [Fintype.card_fin,Fintype.card_coe] at size
  omega

theorem single_site_pivot_after_deleting {V:Type*}[Fintype V]{E:V→V→Prop}{A B U:Set V}{v:V}{k:ℕ}
    (success:Packs k (gated E (insert v U)) (A∩insert v U) (B∩insert v U))
    (off:¬Packs k (gated E U) (A∩U) (B∩U)):
    ∃Z:Finset V,Z.card<k ∧ (Z:Set V)⊆U ∧ avoidTrack E A B (insert v U) Z ∧ ¬avoidTrack E A B U Z:=by
  obtain ⟨Y,yl,cut⟩:=small_vertex_cut off
  let Z:=Y.filter (·∈U)
  have zl:Z.card<k:=(Y.card_filter_le _).trans_lt yl
  refine ⟨Z,zl,(fun _ hx=>(Finset.mem_filter.mp hx).2),avoids_small success Z zl,?_⟩
  rintro ⟨P,avoid⟩
  obtain ⟨x,hit,mem⟩:=cut P
  exact Set.disjoint_left.mp avoid hit (Finset.mem_filter.mpr ⟨mem,used_open P hit⟩)

#print axioms avoids_small
#print axioms single_site_pivot_after_deleting
end KiwiLean.R404.VertexMenger