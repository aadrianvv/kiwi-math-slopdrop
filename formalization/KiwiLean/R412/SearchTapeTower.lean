import KiwiLean.R412.SearchTapeAddress
import KiwiLean.R412.SearchTapeDrawSplit
import KiwiLean.R412.ClockMemo

/-! Successive clock levels retain only materialized split tables.
First-match layer scans implement the original overwrite of colour and
padding for that level, including the fallback for every not-yet written
level and the exact behavior if a level is written twice. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Bump Bump.Exact Shifts.Exact
variable {X : Type} {M : ℕ}

structure TapeTower (X : Type) (M : ℕ) where
  root : X
  layers : List (ℕ×SplitRows X M)

def TapeTower.layer (s : TapeTower X M) (h : ℕ) :=
  firstCell eqAddr (⟨[],[]⟩:SplitRows X M) h s.layers

def TapeTower.col (s : TapeTower X M) (tag : Fin M×X→Fin M×X→Bool×ℕ) (h : ℕ) (i : Fin M) (x : X) :=
  let v:=s.layer h;let t:=firstCell tag s.root (i,x) v.1.names
  (t.1,v.2+t.2+3)

def TapeTower.pad (s : TapeTower X M) (hm : 0<M) (eq : X→X→Bool×ℕ) (h : ℕ) (x : X) :=
  let v:=s.layer h;let t:=firstCell eq ⟨0,hm⟩ x v.1.pads
  (t.1,v.2+t.2+3)

def TapeTower.mean (s : TapeTower X M) (hm : 0<M) (eq : X→X→Bool×ℕ) (tag : Fin M×X→Fin M×X→Bool×ℕ) :
    Tower X M :=
  ⟨s.root,fun j i x=>(s.col tag j i x).1,fun j x=>(s.pad hm eq j x).1⟩

def TapeTower.push (s : TapeTower X M) (h : ℕ) (z : SplitRows X M) : TapeTower X M :=
  ⟨s.root,(h+1,z)::s.layers⟩

theorem TapeTower.start_mean (r : X) (hm : 0<M) (eq : X→X→Bool×ℕ) (tag : Fin M×X→Fin M×X→Bool×ℕ) :
    (⟨r,[]⟩:TapeTower X M).mean hm eq tag=(Stage.start r hm).tower := rfl

theorem TapeTower.push_mean (s : TapeTower X M) (hm : 0<M) (eq : X→X→Bool×ℕ) (tag : Fin M×X→Fin M×X→Bool×ℕ)
    (j : ℕ) (z : SplitRows X M) (d : X→X→ℚ) :
    (s.push j z).mean hm eq tag =
    ((⟨s.mean hm eq tag,d⟩:Stage X M).install j (z.decode s.root hm eq tag).colors
      (z.decode s.root hm eq tag).index d).tower := by
  let t:=s.mean hm eq tag
  have K (a) : ((s.push j z).layer a).1=if a=j+1 then z else (s.layer a).1 := by
    change (firstCell eqAddr _ a ((j+1,z)::s.layers)).1=_
    rw [firstCell];dsimp only
    by_cases q:a=j+1
    · rw [ite_eq_left ((eqAddr_read ..).1.mpr q.symm),ite_eq_left q]
    rw [ite_eq_right (mt (eqAddr_read ..).1.mp (Ne.symm q)),ite_eq_right q];rfl
  have C : (fun a i x=>((s.push j z).col tag a i x).1)=
      Function.update t.color (j+1) (z.decode s.root hm eq tag).colors := by
    funext a i x
    change (firstCell tag s.root _ ((s.push j z).layer a).1.names).1=_
    rw [K];by_cases q:a=j+1
    · subst a;simp [SplitRows.decode]
    rw [ite_eq_right q,Function.update_of_ne q];rfl
  have P : (fun a x=>((s.push j z).pad hm eq a x).1)=
      Function.update t.padded (j+1) (z.decode s.root hm eq tag).index := by
    funext a x
    change (firstCell eq ⟨0,hm⟩ _ ((s.push j z).layer a).1.pads).1=_
    rw [K];by_cases q:a=j+1
    · subst a;simp [SplitRows.decode]
    rw [ite_eq_right q,Function.update_of_ne q];rfl
  exact congrArg₂ (Tower.mk s.root) C P

theorem layer_visits (s : TapeTower X M) (i : ℕ) :
    (s.layer i).2≤1+s.layers.length*(2*i+5) := by
  let ls:=s.layers;change (firstCell eqAddr _ i ls).2≤1+ls.length*(2*i+5)
  induction ls with
  | nil=>simp [firstCell]
  | cons a t ih=>
    rcases a with ⟨k,z⟩;rw [firstCell,List.length_cons,Nat.succ_mul];dsimp only
    have H:=(eqAddr_read k i).2;split <;>omega

#print axioms TapeTower.start_mean
#print axioms TapeTower.push_mean
#print axioms layer_visits
end KiwiLean.R412.BitWork
