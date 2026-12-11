import KiwiLean.ClumsyPacking.AuditA4SyncCount
import Mathlib.Combinatorics.SimpleGraph.Paths

namespace KiwiLean.AuditA4
open SimpleGraph

variable {V W X : Type*} [AddCommGroup X]

def stepWord {A : SimpleGraph V} (f : V → X) : {a b : V} → A.Walk a b → List X
  | _,_,.nil => []
  | _,_,@Walk.cons _ _ a c _ _ p => (f c-f a)::stepWord f p

theorem stepWord_map {A : SimpleGraph V} {B : SimpleGraph W} (f : A →g B) (h : W → X)
    {a b : V} (p : A.Walk a b) : stepWord h (p.map f) = stepWord (h∘f) p := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [Walk.map,stepWord,ih]

def syncFstHom (A : SimpleGraph V) (B : SimpleGraph W) (f : V → X) (g : W → X) (z : X) :
    syncGraph A B f g z →g A :=
  ⟨fun u => u.val.1,fun h => h.1⟩

def syncSndHom (A : SimpleGraph V) (B : SimpleGraph W) (f : V → X) (g : W → X) (z : X) :
    syncGraph A B f g z →g B :=
  ⟨fun u => u.val.2,fun h => h.2⟩

theorem sync_path_stepWords (A : SimpleGraph V) (B : SimpleGraph W) (f : V → X) (g : W → X) (z : X)
    {a b : FiberPair f g z} (p : (syncGraph A B f g z).Walk a b) :
    stepWord f (p.map (syncFstHom A B f g z)) =
      stepWord g (p.map (syncSndHom A B f g z)) := by
  rw [stepWord_map,stepWord_map]
  induction p with
  | nil => rfl
  | @cons a c b h p ih =>
    simp only [stepWord,List.cons.injEq,ih,and_true,Function.comp_apply]
    change f c.val.1-f a.val.1=g c.val.2-g a.val.2
    exact equal_steps a.prop c.prop

theorem sync_walk_of_words {A : SimpleGraph V} {B : SimpleGraph W} (f : V → X) (g : W → X) (z : X)
    {a b : V} (p : A.Walk a b) {c d : W} (q : B.Walk c d)
    (hu : f a-g c=z) (hv : f b-g d=z)
    (h : stepWord f p=stepWord g q) :
    (syncGraph A B f g z).Reachable ⟨(a,c),hu⟩ ⟨(b,d),hv⟩ := by
  induction p generalizing c d with
  | nil =>
    cases q with
    | nil => exact ⟨Walk.nil⟩
    | cons h q => simp [stepWord] at h
  | @cons a a' b hab p ih =>
    cases q with
    | nil => simp [stepWord] at h
    | @cons c c' d hcd q =>
      have H := List.cons.inj h
      have hw : f a'-g c'=z := (equal_differences H.1).trans hu
      have hr := ih q hw hv H.2
      have hA : (syncGraph A B f g z).Adj
          (⟨(a,c),hu⟩ : FiberPair f g z) ⟨(a',c'),hw⟩ := ⟨hab,hcd⟩
      exact hA.reachable.trans hr

theorem fiberPair_snd_injective {f : V → X} {g : W → X} {z : X} (hf : Function.Injective f) :
    Function.Injective (fun x : FiberPair f g z => x.val.2) := by
  intro u v h
  apply Subtype.ext
  apply Prod.ext _ h
  apply hf
  have hu := u.prop
  have hv := v.prop
  change u.val.2=v.val.2 at h
  change f u.val.1-g u.val.2=z at hu
  change f v.val.1-g v.val.2=z at hv
  rw [h] at hu
  exact sub_left_inj.mp (hu.trans hv.symm)

theorem sync_reachable_iff_tree_words {A : SimpleGraph V} {B : SimpleGraph W}
    (hA : A.IsAcyclic) (hB : B.IsAcyclic) (f : V → X) (g : W → X)
    (hf : Function.Injective f) (hg : Function.Injective g) {z : X}
    (u v : FiberPair f g z) (p : A.Path u.val.1 v.val.1) (q : B.Path u.val.2 v.val.2) :
    (syncGraph A B f g z).Reachable u v ↔ stepWord f p.val=stepWord g q.val := by
  classical
  constructor
  · rintro ⟨w⟩
    let pf := syncFstHom A B f g z
    let pg := syncSndHom A B f g z
    have Hf : Function.Injective pf := fiberPair_fst_injective hg
    have Hg : Function.Injective pg := fiberPair_snd_injective hf
    let L : A.Path u.val.1 v.val.1 := ⟨w.bypass.map pf,w.bypass_isPath.map Hf⟩
    let R : B.Path u.val.2 v.val.2 := ⟨w.bypass.map pg,w.bypass_isPath.map Hg⟩
    have HW : stepWord f L.val=stepWord g R.val := sync_path_stepWords A B f g z w.bypass
    rw [(hA.subsingleton_path _ _).elim L p,(hB.subsingleton_path _ _).elim R q] at HW
    exact HW
  · intro H
    exact sync_walk_of_words f g z p.val q.val u.prop v.prop H

#print axioms sync_walk_of_words
#print axioms sync_reachable_iff_tree_words
end KiwiLean.AuditA4
