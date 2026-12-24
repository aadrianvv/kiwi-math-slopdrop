import KiwiLean.R412.SearchTapeCenters
import KiwiLean.R412.SearchTapeBellmanWork
import KiwiLean.R412.RationalClock

/-! The numerical path metric of a clock cell. Every extra coordinate
uses the actual decoded ancestor, not a supplied centre family. The path
program performs Bellman table construction and then reads the winning
list on signed binary LP coordinates, with no shortest-path oracle. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Bump Bump.Exact Clock.ExactClock Adaptive
variable {X I : Type} {m M N : ℕ}

def makeLinks (base : ℕ→X→X→Fin m×ℕ) (extra : ℕ→ℕ→X→X→X→Fin m×ℕ)
    (center : ℕ→X×ℕ) (h : ℕ) (u v : X) :=
  let d:=base h u v
  let q:=gather (fun i=>let s:=center i;let z:=extra h i s.1 u v;(z.1,s.2+z.2+3)) (List.range h)
  (d.1::q.1,d.2+q.2+3*(h+1)+3)

theorem makeLinks_val (base : ℕ→X→X→Fin m×ℕ) (extra : ℕ→ℕ→X→X→X→Fin m×ℕ)
    (center : ℕ→X×ℕ) (h : ℕ) (u v : X) :
    (makeLinks base extra center h u v).1=(base h u v).1::
      (List.range h).map (fun i=>(extra h i (center i).1 u v).1) := by
  simp [makeLinks,gather_rows]

theorem makeLinks_work (base : ℕ→X→X→Fin m×ℕ) (extra : ℕ→ℕ→X→X→X→Fin m×ℕ)
    (center : ℕ→X×ℕ) (h C A : ℕ) (u v : X)
    (B : (base h u v).2≤C) (Z : ∀j<h,∀x,(extra h j x u v).2≤C) (H : ∀j<h,(center j).2≤A) :
    (makeLinks base extra center h u v).2≤C+(1+h*(A+C+6))+3*(h+1)+3 := by
  let f (i : ℕ):=let s:=center i;let z:=extra h i s.1 u v;(z.1,s.2+z.2+3)
  have F (j : ℕ) (hj : j∈List.range h) : (f j).2≤A+C+3 :=
    Nat.add_le_add_right (Nat.add_le_add (H j (List.mem_range.mp hj)) (Z j (List.mem_range.mp hj) _)) 3
  have P:=gather_cost f (List.range h) _ F
  rw [List.length_range,show A+C+3+3=A+C+6 by omega] at P
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add B P) _) 3

def pathMeter (eq : X→X→Bool×ℕ) (links : X→X→List (Fin m)×ℕ) (direct : X→X→Fin m×ℕ)
    (x : TapeRow m) (xs : List X) (u v : X) :=
  let t:=vertexTable eq links direct x xs v (xs.length-1)
  let p:=lineMeter eq links direct x u v t.1
  let a:=pathTotal x p.1
  (a.1,t.2+p.2+a.2+2*xs.length+5)

theorem pathMeter_read [Fintype X] [DecidableEq X] (eq : X→X→Bool×ℕ) (E : ∀u v,(eq u v).1=true ↔ u=v)
    (links : X→X→List (Fin m)×ℕ) (direct : X→X→Fin m×ℕ) (x : TapeRow m) (ok : x.ok)
    (xs : List X) (L : xs.length=Fintype.card X) (u v : X) :
    CertifiedTape (pathMeter eq links direct x xs u v).1 ∧
      (pathMeter eq links direct x xs u v).1.read=
        cost x.point (Bellman.shortest (fun a b=>(links a b).1) (fun a b=>(direct a b).1) x.point xs u v) := by
  let t:=vertexTable eq links direct x xs v (xs.length-1);let p:=lineMeter eq links direct x u v t.1
  have V:=pathTotal_spec x ok p.1
  refine ⟨V.1,V.2.trans ?_⟩
  apply congrArg (cost x.point)
  unfold Bellman.shortest;dsimp only [p,t]
  rw [lineMeter_value eq E _ _ _ ok,vertexTable_value eq E _ _ _ ok,L]

theorem clockPath_value_at [Fintype X] [DecidableEq X] (s : TapeTower X M) (hm : 0<M)
    (eq : X→X→Bool×ℕ) (tag : Fin M×X→Fin M×X→Bool×ℕ) (E : ∀a b,(eq a b).1=true ↔ a=b)
    (Q : Kit X I M N m) (x : TapeRow m) (ok : x.ok) (pv : x.point=Q.values)
    (base : ℕ→X→X→Fin m×ℕ) (extra : ℕ→ℕ→X→X→X→Fin m×ℕ)
    (h : ℕ) (B : ∀x y,(base h x y).1=Q.coor.base h x y)
    (D : ∀i<h,∀z x y,(extra h i z x y).1=Q.coor.extra h i z x y)
    (L : Q.vertices.length=Fintype.card X) (a : Cell X M) (u v : X) :
    let center:=centerAt (seedAt s eq tag) (selectAt s hm eq tag) h a s.root
    (pathMeter eq (makeLinks base extra center h) (base h) x Q.vertices u v).1.read=
      Q.path (s.mean hm eq tag) h a u v := by
  intro center
  let t:=s.mean hm eq tag
  have C (i) : (center i).1=centresWith t t.fastSeed h a t.fallback i := by
    have H:=centerAt_val t (seedAt s eq tag) (selectAt s hm eq tag) (fun h x=>selectAt_val ..) h a s.root i
    have F : (fun h a=>(seedAt s eq tag h a).1)=t.fastSeed := funext fun _=>funext fun _=>seedAt_val s hm eq tag E _ _
    rw [F] at H;exact H
  rw [(pathMeter_read eq E _ _ _ ok _ L u v).2,pv,Kit.path]
  congr 2
  · funext u v;rw [makeLinks_val,B]
    apply congrArg (List.cons _);apply List.map_congr_left;intro i hi;rw [D i (List.mem_range.mp hi),C]
  funext u v;exact B u v

theorem clockPath_value [Fintype X] [DecidableEq X] (s : TapeTower X M) (hm : 0<M)
    (eq : X→X→Bool×ℕ) (tag : Fin M×X→Fin M×X→Bool×ℕ) (E : ∀a b,(eq a b).1=true ↔ a=b)
    (Q : Kit X I M N m) (x : TapeRow m) (ok : x.ok) (pv : x.point=Q.values)
    (base : ℕ→X→X→Fin m×ℕ) (extra : ℕ→ℕ→X→X→X→Fin m×ℕ)
    (B : ∀j x y,(base j x y).1=Q.coor.base j x y)
    (D : ∀j i z x y,(extra j i z x y).1=Q.coor.extra j i z x y)
    (L : Q.vertices.length=Fintype.card X) (h : ℕ) (a : Cell X M) (u v : X) :
    let center:=centerAt (seedAt s eq tag) (selectAt s hm eq tag) h a s.root
    (pathMeter eq (makeLinks base extra center h) (base h) x Q.vertices u v).1.read=
      Q.path (s.mean hm eq tag) h a u v :=
  clockPath_value_at s hm eq tag E Q x ok pv base extra h (B h) (fun i _=>D h i) L a u v

#print axioms makeLinks_work
#print axioms pathMeter_read
#print axioms clockPath_value
end KiwiLean.R412.BitWork
