import KiwiLean.R412.SearchTapeMarkGrid

/-! A threshold predecessor includes its left anchor even on nonempty
input: max over the observable strict sublevel set with that anchor.
This differs from using the left endpoint as an empty-list fallback. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Threshold

def beforeQ (t u : Fraction) := let p:=leQ t u;(!p.1,p.2+2)
theorem beforeQ_true {u t:Fraction} (U:u.valid) (T:t.valid) :
    (beforeQ t u).1=true ↔ u.read<t.read := by
  change (!(leQ t u).1)=true ↔ _
  rw [Bool.not_eq_true',Bool.eq_false_iff]
  exact (not_congr (leQ_read T U)).trans not_le

def predWord (grid : List Fraction) (a t : Fraction) :=
  let f:=filterWire (beforeQ t) grid;let z:=compete true a f.1
  (z.1,f.2+z.2+3)

theorem predWord_spec {grid:List Fraction} {S:Finset ℚ} (E:∀q,q∈grid.map Fraction.read ↔ q∈S)
    {a t:Fraction} (A:a.valid) (T:t.valid) (F:∀u∈grid,u.valid) :
    (predWord grid a t).1∈a::grid ∧ (predWord grid a t).1.read=prev S a.read t.read := by
  classical
  let l:=(filterWire (beforeQ t) grid).1;let p:=(compete true a l).1
  have B (x) : x∈l ↔ x∈grid ∧ x.read<t.read := by
    rw [show l=grid.filter _ from filterWire_eq ..,List.mem_filter]
    constructor
    · rintro ⟨mem,h⟩;exact ⟨mem,(beforeQ_true (F _ mem) T).mp h⟩
    rintro ⟨mem,h⟩;exact ⟨mem,(beforeQ_true (F _ mem) T).mpr h⟩
  have V (z) (hz:z∈l) := F z ((B z).mp hz).1
  obtain ⟨m,e⟩:=compete_attains true a l A V
  change p∈a::l at m
  have gt (z) (hz:z∈a::l) : z.read≤p.read := e z hz
  have m' : p∈a::grid := by
    rcases List.mem_cons.mp m with h|h
    · exact List.mem_cons.mpr (.inl h)
    exact List.mem_cons_of_mem _ ((B _).mp h).1
  refine ⟨m',le_antisymm ?_ ?_⟩
  · rcases List.mem_cons.mp m with h|h
    · change p.read≤_;rw [h];exact le_prev .. 
    obtain ⟨mem,lt⟩:=(B _).mp h
    exact lower_prev _ ((E _).mp (List.mem_map.mpr ⟨_,mem,rfl⟩)) lt
  change prev S a.read t.read≤p.read
  unfold prev last
  apply Finset.max'_le
  intro q hq;rcases Finset.mem_insert.mp hq with h|h
  · rw [h];exact gt a List.mem_cons_self
  obtain ⟨x,hx,eq⟩:=List.mem_map.mp ((E _).mpr (Finset.mem_filter.mp h).1)
  have lx : x.read<t.read := eq ▸ (Finset.mem_filter.mp h).2
  rw [←eq];exact gt x (List.mem_cons_of_mem _ ((B x).mpr ⟨hx,lx⟩))

def predCap (L w : ℕ) := (1+L*(compareFee w+5))+(1+L*(cmpCap w+3))+3

theorem predWord_work (grid:List Fraction) (a t:Fraction) (w:ℕ)
    (A:a.valid ∧ a.width≤w) (T:t.width≤w) (F:∀u∈grid,u.valid ∧ u.width≤w) :
    (predWord grid a t).2≤predCap grid.length w := by
  let f:=filterWire (beforeQ t) grid
  have FW:=filterWire_fee (beforeQ t) grid (compareFee w+2) (fun u hu=>
    Nat.add_le_add_right (leQ_work t u T (F u hu).2) 2)
  have e : f.1=grid.filter _ := filterWire_eq .. 
  have H (u) (hu:u∈f.1) := F u (List.mem_filter.mp (e ▸ hu)).1
  have v:=compete_work true a f.1 w A H
  have n : f.1.length≤grid.length := e ▸ List.length_filter_le ..
  have v':=(v.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ n) 1))
  change f.2+(compete true a f.1).2+3≤_
  change f.2≤1+grid.length*(compareFee w+2+3) at FW
  rw [show compareFee w+2+3=compareFee w+5 by omega] at FW
  exact Nat.add_le_add_right (Nat.add_le_add FW v') 3

#print axioms predWord_spec
#print axioms predWord_work
end KiwiLean.R412.BitWork
