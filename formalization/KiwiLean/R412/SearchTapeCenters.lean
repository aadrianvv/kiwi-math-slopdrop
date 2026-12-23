import KiwiLean.R412.SearchTapeTower
import KiwiLean.R412.ExecutableClockProbes

/-! Follow a single ancestor chain on materialized layers, visiting each
ancestor once. Both the actual test of the seed colour and the padding
lookup remain explicit even on a split that would not be geometrically good. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Bump Bump.Exact Clock.ExactClock
variable {X : Type} {M m : ℕ}

def seedAt (s : TapeTower X M) (eq : X→X→Bool×ℕ) (tag : Fin M×X→Fin M×X→Bool×ℕ) (h : ℕ) (a : Cell X M) :=
  let v:=s.col tag h a.1 a.2;let b:=eq v.1 a.2
  (if b.1 then a.2 else s.root,v.2+b.2+3)

def selectAt (s : TapeTower X M) (hm : 0<M) (eq : X→X→Bool×ℕ)
    (tag : Fin M×X→Fin M×X→Bool×ℕ) (h : ℕ) (x : X) :=
  let p:=s.pad hm eq h x;let c:=s.col tag h p.1 x
  ((p.1,c.1),p.2+c.2+3)

def rise (seed : ℕ→Cell X M→X×ℕ) (select : ℕ→X→Cell X M×ℕ) (j : ℕ) (a : Cell X M) :
    ℕ→Cell X M×ℕ
  | 0=>(a,1)
  | k+1=>let r:=rise seed select j a k;let h:=subAddr j k;let h':=subAddr j (k+1)
         let y:=seed h.1 r.1;let p:=select h'.1 y.1
         (p.1,r.2+h.2+h'.2+y.2+p.2+6)

def centerAt (seed : ℕ→Cell X M→X×ℕ) (select : ℕ→X→Cell X M×ℕ) (j : ℕ) (a : Cell X M)
    (fallback : X) (h : ℕ) :=
  let d:=subAddr j h
  match d.1 with
  | 0=>(fallback,d.2+2)
  | k+1=>let r:=rise seed select j a k;let c:=seed (h+1) r.1
         (c.1,d.2+r.2+c.2+4)

theorem seedAt_val [DecidableEq X] (s : TapeTower X M) (hm : 0<M) (eq : X→X→Bool×ℕ)
    (tag : Fin M×X→Fin M×X→Bool×ℕ) (E : ∀u v,(eq u v).1=true ↔ u=v) (h : ℕ) (a : Cell X M) :
    (seedAt s eq tag h a).1=(s.mean hm eq tag).fastSeed h a := by
  change (if (eq (s.col tag h a.1 a.2).1 a.2).1 then _ else _)=if (s.col tag h a.1 a.2).1=a.2 then _ else _
  by_cases h : (s.col tag h a.1 a.2).1=a.2
  · rw [ite_eq_left ((E ..).mpr h),ite_eq_left h]
  rw [ite_eq_right (mt (E ..).mp h),ite_eq_right h];rfl

theorem selectAt_val (s : TapeTower X M) (hm : 0<M) (eq : X→X→Bool×ℕ)
    (tag : Fin M×X→Fin M×X→Bool×ℕ) (h : ℕ) (x : X) :
    (selectAt s hm eq tag h x).1=selectCell (s.mean hm eq tag) h x := rfl

theorem rise_val (s : Tower X M) (seed : ℕ→Cell X M→X×ℕ) (select : ℕ→X→Cell X M×ℕ)
    (S : ∀h x,(select h x).1=selectCell s h x) (j : ℕ) (a : Cell X M) (k : ℕ) :
    (rise seed select j a k).1=climbWith s (fun h a=>(seed h a).1) j a k := by
  induction k with
  | zero=>rfl
  | succ k ih=>simp only [rise,climbWith,(subAddr_read j k).1,(subAddr_read j (k+1)).1,S,ih]

theorem centerAt_val (s : Tower X M) (seed : ℕ→Cell X M→X×ℕ) (select : ℕ→X→Cell X M×ℕ)
    (S : ∀h x,(select h x).1=selectCell s h x) (j : ℕ) (a : Cell X M) (x : X) (h : ℕ) :
    (centerAt seed select j a x h).1=centresWith s (fun h a=>(seed h a).1) j a x h := by
  unfold centerAt centresWith; dsimp only
  cases t : (subAddr j h).1 with
  | zero=>have H:=(subAddr_read j h).1;rw [t] at H
          rw [ite_eq_right (by omega)]
  | succ k=>have H:=(subAddr_read j h).1;rw [t] at H;have z : k=j-(h+1) := by omega
            rw [ite_eq_left (by omega)]
            change (seed (h+1) (rise seed select j a k).1).1=_
            rw [rise_val s seed select S,z]

def climbTick (j K : ℕ) := 2*(2*j+2)+2*K+6

theorem rise_work (seed : ℕ→Cell X M→X×ℕ) (select : ℕ→X→Cell X M×ℕ) (j : ℕ) (a : Cell X M) (k K : ℕ)
    (S : ∀i≤j,∀a,(seed i a).2≤K) (C : ∀i≤j,∀x,(select i x).2≤K) :
    (rise seed select j a k).2≤1+k*climbTick j K := by
  induction k with
  | zero=>simp [rise]
  | succ k ih=>
    let r:=rise seed select j a k;let d:=subAddr j k;let t:=subAddr j (k+1)
    have D:=subAddr_read j k;have T:=subAddr_read j (k+1)
    have W:=(S d.1 (D.1 ▸ Nat.sub_le ..) r.1)
    have V:=(C t.1 (T.1 ▸ Nat.sub_le ..) (seed d.1 r.1).1)
    have DH : d.2≤2*j+2 := D.2;have TH : t.2≤2*j+2 := T.2
    change r.2≤_ at ih
    change r.2+d.2+t.2+(seed d.1 r.1).2+(select t.1 (seed d.1 r.1).1).2+6≤1+(k+1)*climbTick j K
    have step:(d.2+t.2+(seed d.1 r.1).2+(select t.1 (seed d.1 r.1).1).2+6)≤climbTick j K := by
      unfold climbTick;omega
    rw [Nat.succ_mul k (climbTick j K)];omega

def centerFee (j K : ℕ) := (2*j+2)+(1+j*climbTick j K)+K+4

theorem centerAt_work (seed : ℕ→Cell X M→X×ℕ) (select : ℕ→X→Cell X M×ℕ) (j : ℕ) (a : Cell X M) (x : X)
    (h K : ℕ) (S : ∀i≤j,∀a,(seed i a).2≤K) (C : ∀i≤j,∀x,(select i x).2≤K) :
    (centerAt seed select j a x h).2≤centerFee j K := by
  obtain ⟨D,F⟩:=subAddr_read j h
  unfold centerAt;dsimp only
  cases t:(subAddr j h).1 with
  | zero=>change (subAddr j h).2+2≤_;unfold centerFee;omega
  | succ k=>
    rw [t] at D
    have B:=rise_work seed select j a k K S C
    have A:=(S (h+1) (by omega) (rise seed select j a k).1)
    have T:=Nat.mul_le_mul_right (climbTick j K) (show k≤j by omega)
    change (subAddr j h).2+(rise seed select j a k).2+(seed (h+1) (rise seed select j a k).1).2+4≤_
    unfold centerFee;omega

#print axioms rise_val
#print axioms centerAt_val
#print axioms centerAt_work
end KiwiLean.R412.BitWork
