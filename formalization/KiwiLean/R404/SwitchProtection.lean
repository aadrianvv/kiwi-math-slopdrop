import KiwiLean.R404.SwitchSectors

/-! Exploration cannot discover either of the other two arms. At a
first violation, the two predecessor paths and the two unrevealed
arms contradict the exterior winding obstruction. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Switch
open Set Clock
open scoped Classical

def first (v : Bool) : Fin 4 := if v then 1 else 0
def second (v : Bool) : Fin 4 := if v then 2 else 1

def active (v : Bool) (i : Fin 4) : Prop := i = first v ∨ i = second v

def readSet (R : ℕ) (v : Bool) (ω : Config) : Set Site :=
  {x | Seen (shell R) (fstRay v) (sndRay v) ω x}

theorem fst_eq (v : Bool) : fstRay v = spoke (first v) := by cases v <;> rfl
theorem snd_eq (v : Bool) : sndRay v = spoke (second v) := by cases v <;> rfl

theorem active_side {v : Bool} {i j : Fin 4} (hi : active v i) (hj : active v j)
    (ne : i ≠ j) : side i ≠ side j := by
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> cases v <;> first | exact (ne rfl).elim | decide

namespace Star
variable {R : ℕ} {ω : Config} {v : Bool} (A : Star R ω)

def guard (v : Bool) : Set Site := {x | ∀ k, ¬active v k → x ∉ A.extended k}

def track (v : Bool) (i : Fin 4) : Set Site :=
  {x | x ∈ shell R ∧ x ∈ readSet R v ω ∧ x ∈ A.guard v ∧ ω x = A.col i}

theorem start_track (i : Fin 4) (hi : active v i) : spoke i ∈ A.track v i := by
  refine ⟨A.inside i (A.base i),?_,?_,A.pure i _ (A.base i)⟩
  · rcases hi with rfl|rfl
    · rw [←fst_eq]; exact Seen.left
    rw [←snd_eq]; exact Seen.right
  intro k hk g
  exact disjoint_left.mp (A.extended_disjoint (show k ≠ i by rintro rfl; exact hk hi)) g (A.base i)

theorem active_col {i j : Fin 4} (diff : A.col (first v) ≠ A.col (second v))
    (hi : active v i) (hj : active v j) (ne : i ≠ j) : A.col i ≠ A.col j := by
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
    first | exact (ne rfl).elim | exact diff | exact diff.symm

private theorem forbidden (rp : 1 ≤ R) (diff : A.col (first v) ≠ A.col (second v))
    {i j : Fin 4} (hi : active v i) (hj : ¬ active v j) (eq : side i = side j)
    {x q : Site} (path : Walk (A.track v i) (spoke i) x) (touch : adjacent x q) :
    q ∉ A.extended j := by
  intro qj
  let V := A.track v i ∪ A.extended j
  have room : V ⊆ shell R := union_subset (fun _ hx => hx.1) (A.extended_room rp j)
  have miss (k : Fin 4) (other : side k ≠ side i) : Disjoint V (A.region k) := by
    refine Disjoint.union_left (disjoint_left.mpr ?_)
      (A.extended_disjoint (fun e => other (by rw [←e,eq])))
    intro y hy h
    by_cases activeK : active v k
    · exact A.active_col diff hi activeK (fun e => other (by rw [e]))
        (hy.2.2.2.symm.trans (A.pure _ y h))
    exact hy.2.2.1 k activeK (A.expanded h)
  apply A.no_link (show i ≠ j by rintro rfl; exact hj hi) eq room miss
  exact ((path.mono (V:=V) subset_union_left).tail touch (Or.inr qj)).trans
    ((A.extended_conn _ _ qj).symm.mono subset_union_right)

theorem reached (rp : 1 ≤ R) (diff : A.col (first v) ≠ A.col (second v)) {x : Site}
    (hx : x ∈ readSet R v ω) : ∃ i, active v i ∧ Walk (A.track v i) (spoke i) x := by
  change Seen _ _ _ _ _ at hx
  induction hx with
  | left =>
    rw [fst_eq]
    exact ⟨_,Or.inl rfl,Walk.refl (A.start_track _ (Or.inl rfl))⟩
  | right =>
    rw [snd_eq]
    exact ⟨_,Or.inr rfl,Walk.refl (A.start_track _ (Or.inr rfl))⟩
  | @add x y w hx hy ne valid xw yw ix iy =>
    obtain ⟨i,hi,P⟩ := ix
    obtain ⟨j,hj,Q⟩ := iy
    have xi := P.target_mem.2.2.2
    have yj := Q.target_mem.2.2.2
    have sides := active_side hi hj (by intro eq; exact ne (by rw [xi,yj,eq]))
    have safe : w ∈ A.guard v := by
      intro k hk
      by_cases eq : side i = side k
      · exact A.forbidden rp diff hi hk eq P xw
      have other : side j = side k := by
        cases e : side i <;> cases f : side j <;> cases g : side k <;> simp_all
      exact A.forbidden rp diff hj hk other Q yw
    have seen : w ∈ readSet R v ω := Seen.add hx hy ne valid xw yw
    by_cases col : ω w = ω x
    · exact ⟨i,hi,P.tail xw ⟨valid,seen,safe,col.trans xi⟩⟩
    have wy : ω w = ω y := by
      cases a : ω w <;> cases b : ω x <;> cases c : ω y <;> simp_all
    exact ⟨j,hj,Q.tail yw ⟨valid,seen,safe,wy.trans yj⟩⟩

private theorem neighbors {x : Site} (h : adjacent 0 x) :
    (∃ i : Fin 4, x = spoke i) ∨ x = neighbor 4 ∨ x = neighbor 5 := by
  suffices x = spoke 0 ∨ x = spoke 1 ∨ x = spoke 2 ∨ x = spoke 3 ∨
      x = neighbor 4 ∨ x = neighbor 5 by
    rcases this with e|e|e|e|e
    · exact Or.inl ⟨_,e⟩
    · exact Or.inl ⟨_,e⟩
    · exact Or.inl ⟨_,e⟩
    · exact Or.inl ⟨_,e⟩
    exact Or.inr e
  obtain ⟨a,b⟩ := x
  simp [adjacent,abs_eq_max_neg] at h
  norm_num [spoke,dir,neighbor]
  omega

theorem no_extra (rp : 1 ≤ R) (diff : A.col (first v) ≠ A.col (second v))
    (x : Site) (hx : Seen (shell R) (fstRay v) (sndRay v) ω x)
    (adj : adjacent 0 x) : x = fstRay v ∨ x = sndRay v := by
  obtain ⟨i,_,p⟩ := A.reached rp diff hx
  have free := p.target_mem.2.2.1
  rcases neighbors adj with ⟨j,rfl⟩|extra
  · have act : active v j := by
      by_contra miss
      exact free j miss (A.expanded (A.base j))
    rw [fst_eq,snd_eq]
    exact act.imp (congrArg spoke) (congrArg spoke)
  exact (free 3 (by cases v <;> simp [active,first,second]) (Or.inr ⟨rfl,extra⟩)).elim

end Star
#print axioms Star.reached
end KiwiLean.R404.Triangular.Switch
