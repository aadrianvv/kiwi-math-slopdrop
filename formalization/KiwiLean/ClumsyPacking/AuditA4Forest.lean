import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic

namespace KiwiLean.AuditA4

open SimpleGraph

theorem forest_edges_bound {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsAcyclic) :
    G.edgeFinset.card+1≤Fintype.card V := by
  classical
  obtain ⟨T,hGT,_,hT⟩ := SimpleGraph.connected_top.exists_isTree_le_of_le_of_isAcyclic
    (show G≤⊤ from le_top) hG
  have H := Finset.card_le_card (edgeFinset_mono hGT)
  simpa [← hT.card_edgeFinset] using Nat.add_le_add_right H 1

theorem disconnected_forest_strict {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsAcyclic) (hD : ¬G.Connected) :
    G.edgeFinset.card+2≤Fintype.card V := by
  classical
  obtain ⟨T,hGT,_,hT⟩ := SimpleGraph.connected_top.exists_isTree_le_of_le_of_isAcyclic
    (show G≤⊤ from le_top) hG
  have HG : G<T := lt_of_le_of_ne hGT (fun h => hD (h ▸ hT.connected))
  have HE : G.edgeFinset ⊂ T.edgeFinset := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨edgeFinset_mono HG.le,?_⟩
    intro he
    exact HG.ne (le_antisymm hGT (edgeFinset_subset_edgeFinset.mp he.symm.le))
  have H := Finset.card_lt_card HE
  have HC := hT.card_edgeFinset
  omega

variable {V W X : Type*} [AddCommGroup X]

abbrev FiberPair (f : V → X) (g : W → X) (z : X) :=
  {u : V×W // f u.1 - g u.2 = z}

def syncGraph (A : SimpleGraph V) (B : SimpleGraph W) (f : V → X) (g : W → X) (z : X) :
    SimpleGraph (FiberPair f g z) :=
  A.comap (fun x => x.val.1) ⊓ B.comap (fun x => x.val.2)

theorem fiberPair_fst_injective {f : V → X} {g : W → X} {z : X} (hg : Function.Injective g) :
    Function.Injective (fun x : FiberPair f g z => x.val.1) := by
  intro u v h
  apply Subtype.ext
  apply Prod.ext h
  apply hg
  have hu := u.prop
  have hv := v.prop
  change f u.val.1 - g u.val.2 = z at hu
  change f v.val.1 - g v.val.2 = z at hv
  change u.val.1=v.val.1 at h
  rw [h] at hu
  exact sub_right_inj.mp (hu.trans hv.symm)

theorem syncGraph_acyclic_fst {A : SimpleGraph V} {B : SimpleGraph W}
    {f : V → X} {g : W → X} {z : X} (hg : Function.Injective g) (hA : A.IsAcyclic) :
    (syncGraph A B f g z).IsAcyclic := by
  let e : syncGraph A B f g z →g A := ⟨fun v => v.val.1,fun h => h.1⟩
  exact hA.comap e (fiberPair_fst_injective hg)

#print axioms disconnected_forest_strict
#print axioms syncGraph_acyclic_fst
end KiwiLean.AuditA4
