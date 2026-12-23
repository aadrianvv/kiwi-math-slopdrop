import KiwiLean.R412.SearchTapeMemo

/-! A sequence of attempted physical tables: an unsuccessful page rejects
immediately; successful pages retain their ordinal names and stored data.
Completeness and the output of every live lookup follow from traversal, not
from choosing a function on the finite names after success. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
variable {α β:Type}

def collectPages (f:α→Option β×ℕ) : List α→Option (List (α×β))×ℕ
  | []=>(some [],1)
  | j::r=>let a:=f j
          match a.1 with
          | none=>(none,a.2+2)
          | some v=>let b:=collectPages f r
                    (b.1.map (fun xs=>(j,v)::xs),a.2+b.2+4)

theorem collectPages_true (f:α→Option β×ℕ) (l:List α) :
    (collectPages f l).1.isSome=true ↔ ∀j∈l,(f j).1.isSome=true := by
  induction l with
  | nil=>simp [collectPages]
  | cons j r ih=>
    cases h:(f j).1 <;>simp [collectPages,h,Option.isSome_map,ih,List.forall_mem_cons]

theorem collectPages_present (f:α→Option β×ℕ) (l:List α) (rows:List (α×β)) (h:(collectPages f l).1=some rows) :
    rows.map Prod.fst=l ∧ ∀p∈rows,(f p.1).1=some p.2 := by
  induction l generalizing rows with
  | nil=>simp [collectPages] at h;subst rows;simp
  | cons j l ih=>
    cases q:(f j).1 with
    | none=>simp [collectPages,q] at h
    | some v=>
      cases t:(collectPages f l).1 with
      | none=>simp [collectPages,q,t] at h
      | some r=>
        have e:(j,v)::r=rows:=Option.some.inj (by simpa only [collectPages,q,t,Option.map_some] using h)
        subst rows
        obtain ⟨len,good⟩:=ih r t
        refine ⟨by simp [len],?_⟩
        intro p hp;rcases List.mem_cons.mp hp with eq|e
        · exact eq ▸ q
        exact good _ e

theorem collectPages_fees (f:α→Option β×ℕ) (l:List α) (K:ℕ) (C:∀i∈l,(f i).2≤K) :
    (collectPages f l).2≤1+l.length*(K+4) := by
  induction l with
  | nil=>simp [collectPages]
  | cons i l ih=>
    have H:=C i List.mem_cons_self
    have B:=ih (fun u hu=>C u (List.mem_cons_of_mem _ hu))
    cases z:(f i).1 <;>simp only [collectPages,z,List.length_cons,Nat.succ_mul] <;> omega

theorem collectPages_lookup (eq:α→α→Bool×ℕ) (E:∀x y,(eq x y).1=true ↔ x=y)
    (f:α→Option β×ℕ) (l:List α) (rows:List (α×β)) (h:(collectPages f l).1=some rows)
    (d:β) (i:α) (hi:i∈l) : (f i).1=some (firstCell eq d i rows).1 := by
  obtain ⟨e,A⟩:=collectPages_present f l rows h
  have H (p) (hp:p∈rows) : p.2=((f p.1).1.getD d) := by rw [A p hp];rfl
  have g:=firstCell_valid eq E d (fun i=>(f i).1.getD d) rows H i (e ▸ hi)
  have present: (collectPages f l).1.isSome=true := h ▸ rfl
  have P:=(collectPages_true f l).mp present i hi
  cases t:(f i).1 with
  | none=>simp [t] at P
  | some b=>rw [g,t];rfl

#print axioms collectPages_true
#print axioms collectPages_lookup
#print axioms collectPages_fees
end KiwiLean.R412.BitWork
