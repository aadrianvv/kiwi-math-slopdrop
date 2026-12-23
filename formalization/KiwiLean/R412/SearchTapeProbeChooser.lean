import KiwiLean.R412.SearchTapeProbePaths

/-! Inspect the actual ordinal probe list, retaining the first failed
test and its signed physical separator, with the original start, end
and level ordering intact. -/
set_option autoImplicit false
set_option synthInstance.maxSize 2304
set_option maxHeartbeats 180000
namespace KiwiLean.R412.BitWork
open Adaptive Bump Bump.Exact Clock.ExactClock
variable {X:Type} [Fintype X] [DecidableEq X] {m M N:ℕ}

abbrev ProbeKey (X:Type) (N:ℕ):=Fin (N+1)×X×X
def probeOrder (xs:List X) (N:ℕ):List (ProbeKey X N):=
  (List.finRange (N+1)).flatMap (fun j=>xs.flatMap (fun x=>xs.map (fun y=>(j,x,y))))
def namedKey (s:Tower X M) (p:ProbeKey X N) : Probe X N :=
  ⟨p.1,p.2.1,centresWith s s.fastSeed p.1 (selectCell s p.1 p.2.1) p.2.2⟩

omit [Fintype X] in
theorem probeOrder_eq (xs:List X) (s:Tower X M) : (probeOrder xs N).map (namedKey s)=namedProbes s xs := by
  simp only [probeOrder,namedProbes,List.map_flatMap,List.map_map,Function.comp_def,namedKey]

def probeAtKey (s:TapeTower X M) (hm:0<M) (eq:X→X→Bool×ℕ) (tag:Fin M×X→Fin M×X→Bool×ℕ)
    (base:ℕ→X→X→Fin m×ℕ) (extra:ℕ→ℕ→X→X→X→Fin m×ℕ) (v:TapeRow m) (xs:List X) (i:ProbeKey X N) :=
  let a:=selectAt s hm eq tag i.1 i.2.1
  let c:=centerAt (seedAt s eq tag) (selectAt s hm eq tag) i.1 a.1 i.2.2
  let t:=probeFrom eq base extra c v xs i.1 i.2.1
  (t.1,a.2+t.2+3)

theorem probeAtKey_read (s:TapeTower X M) (hm:0<M) (eq:X→X→Bool×ℕ) (tag:Fin M×X→Fin M×X→Bool×ℕ)
    (E:∀x y,(eq x y).1=true ↔ x=y) (base:ℕ→X→X→Fin m×ℕ) (extra:ℕ→ℕ→X→X→X→Fin m×ℕ)
    (d:Coordinates X m) (v:TapeRow m) (ok:v.ok) (xs:List X) (L:xs.length=Fintype.card X)
    (B:∀h≤N,∀x y,(base h x y).1=d.base h x y)
    (F:∀h≤N,∀i<h,∀z x y,(extra h i z x y).1=d.extra h i z x y) (i:ProbeKey X N) :
    (probeAtKey s hm eq tag base extra v xs i).1.map TapeRow.point=witnessed d xs v.point (namedKey (s.mean hm eq tag) i) ∧
    ∀z∈(probeAtKey s hm eq tag base extra v xs i).1,z.ok := by
  let T:=s.mean hm eq tag;let q:=namedKey T i
  let a:=selectAt s hm eq tag i.1 i.2.1
  let c:=centerAt (seedAt s eq tag) (selectAt s hm eq tag) i.1 a.1 i.2.2
  have C (k) : (c k).1=q.centres k := by
    have V:=centerAt_val T (seedAt s eq tag) (selectAt s hm eq tag) (fun j x=>selectAt_val ..) i.1 a.1 i.2.2 k
    have S:(fun j a=>(seedAt s eq tag j a).1)=T.fastSeed:=funext fun j=>funext fun a=>seedAt_val s hm eq tag E j a
    rw [S] at V;exact V
  have j:q.level.val≤N:=Nat.le_of_lt_succ i.1.isLt
  exact probeFrom_read eq E base extra c d q v ok xs L (fun h le=>B h (le.trans j))
    (fun h le=>F h (le.trans j)) (fun k _=>C k)

theorem firstScanned {α β γ η:Type} (f:α→Option β×ℕ) (view:β→η) (key:α→γ) (bad:γ→Bool) (row:γ→η)
    (l:List α) (H:∀i∈l,(f i).1.map view=if bad (key i) then some (row (key i)) else none) :
    (firstSuccess f l).1.map view=((l.map key).find? bad).map row := by
  induction l with
  | nil=>rfl
  | cons i l ih=>
    have h:=H i List.mem_cons_self;have t:=ih (fun u hu=>H u (List.mem_cons_of_mem _ hu))
    cases e:(f i).1 with
    | none=>
      have no:¬bad (key i)=true:=by intro yes;rw [e,ite_eq_left yes] at h;contradiction
      have B:bad (key i)=false:=Bool.eq_false_iff.mpr no
      simp only [firstSuccess,e,List.map_cons,List.find?,B,t]
    | some a=>
      have yes:bad (key i)=true:=by by_contra no;rw [e,ite_eq_right no] at h;contradiction
      rw [e,ite_eq_left yes] at h
      simpa only [firstSuccess,e,List.map_cons,List.find?,yes,Option.map_some] using h

def wordInspect (s:TapeTower X M) (hm:0<M) (eq:X→X→Bool×ℕ) (tag:Fin M×X→Fin M×X→Bool×ℕ)
    (base:ℕ→X→X→Fin m×ℕ) (extra:ℕ→ℕ→X→X→X→Fin m×ℕ) (v:TapeRow m) (xs:List X) (N:ℕ) :=
  let l:=probeOrder xs N
  let z:=firstSuccess (probeAtKey s hm eq tag base extra v xs) l
  (z.1,z.2+6*(N+1)*(xs.length+1)^2+3)

theorem wordInspect_read (s:TapeTower X M) (hm:0<M) (eq:X→X→Bool×ℕ) (tag:Fin M×X→Fin M×X→Bool×ℕ)
    (E:∀x y,(eq x y).1=true ↔ x=y) (base:ℕ→X→X→Fin m×ℕ) (extra:ℕ→ℕ→X→X→X→Fin m×ℕ)
    (d:Coordinates X m) (v:TapeRow m) (ok:v.ok) (xs:List X) (L:xs.length=Fintype.card X)
    (B:∀h≤N,∀x y,(base h x y).1=d.base h x y)
    (F:∀h≤N,∀i<h,∀z x y,(extra h i z x y).1=d.extra h i z x y) :
    (wordInspect s hm eq tag base extra v xs N).1.map TapeRow.point=
      RandomClock.inspect d xs N v.point (s.mean hm eq tag) := by
  let T:=s.mean hm eq tag
  have H:=firstScanned (probeAtKey s hm eq tag base extra v xs) TapeRow.point (namedKey T)
    (d.failedProbe xs v.point) (fun q=>row (d.targetIndex q) (d.selected xs q v.point).flatten)
    (probeOrder xs N) (fun i _=>(probeAtKey_read s hm eq tag E base extra d v ok xs L B F i).1)
  rw [probeOrder_eq] at H
  exact H.trans (by simp [RandomClock.inspect,Coordinates.scan,Function.comp_def,T])

#print axioms wordInspect_read
end KiwiLean.R412.BitWork
