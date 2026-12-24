import KiwiLean.R404.SwitchInterface
import KiwiLean.R404.Dec23GPSArmSeparation

/-! A five-spoke version of interface protection. For each of the
three unrevealed spokes, at least one of the two ends of the explored
edge is separated from that spoke by two other rays. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Five
open Set Clock Function GPSLocal PlaneCell
open Switch (shell Seen)
open scoped Classical

def dir (i : Fin 5) : Fin 6 := Fin.castLE (by decide : 5 ≤ 6) i
def spoke (i : Fin 5) : Site := neighbor (dir i)
def left (v : Fin 3) : Fin 5 := ⟨v.val,by omega⟩
def right (v : Fin 3) : Fin 5 := ⟨v.val+1,by omega⟩
def active (v : Fin 3) (i : Fin 5) := i = left v ∨ i = right v
instance decActive (v : Fin 3) (i : Fin 5) : Decidable (active v i) := by
  unfold active; infer_instance

structure Star (R : ℕ) (ω : Config) (f : Fin 5 → Bool) where
  region : Fin 5 → Set Site
  disjoint : Pairwise (Disjoint on region)
  inside : ∀ i, region i ⊆ shell R
  pure : ∀ i, ∀ x ∈ region i, ω x = f i
  start : ∀ i, ∀ x ∈ region i, adjacent 0 x → x = spoke i
  conn : ∀ i, ∀ x ∈ region i, Walk (region i) (spoke i) x
  ends : ∀ i, ∃ x ∈ region i, latticeDist 0 x = R

variable {R : ℕ} {ω : Config} {v : Fin 3} {f : Fin 5 → Bool}

private def sector (i : Fin 5) : Fin 6 := dir i + 5

private def blocked (i j : Fin 5) : Prop :=
  ∃ a b : Fin 5, a ≠ i ∧ b ≠ i ∧ a ≠ j ∧ b ≠ j ∧ sector a ≤ sector b ∧
    ((sector a ≤ sector i ∧ sector i < sector b) ≠ (sector a ≤ sector j ∧ sector j < sector b))

private instance decBlocked (i j : Fin 5) : Decidable (blocked i j) := by
  unfold blocked; infer_instance

set_option maxHeartbeats 1500000 in
private theorem choose_block : ∀ (v : Fin 3) (i j k : Fin 5), active v i → active v j →
    i ≠ j → ¬active v k → blocked i k ∨ blocked j k := by decide

namespace Star
variable (A : Star R ω f)

theorem path (i : Fin 5) : ∃ t, latticeDist 0 t = R ∧ Walk (A.region i) (spoke i) t := by
  obtain ⟨x,hx,edge⟩ := A.ends i
  exact ⟨x,edge,A.conn i x hx⟩

theorem base (i : Fin 5) : spoke i ∈ A.region i := by
  obtain ⟨_,_,p⟩ := A.path i
  exact p.1

private theorem no_link {i j : Fin 5} (block : blocked i j)
    {U : Set Site} (room : U ⊆ shell R)
    (apart : ∀ k, k ≠ i → k ≠ j → Disjoint U (A.region k)) :
    ¬Walk U (spoke i) (spoke j) := by
  intro walk
  let V := insert (0:Site) U
  have inside : V ⊆ boxAround 0 R := by
    rintro u (hub|h)
    · rw [hub];simp [boxAround,latticeDist_self]
    exact (room h).1
  have coord (l : Fin 5) : spoke l = starRay 0 (sector l) := by
    have H := clock_to_star 0 (sector l)
    rw [zero_add,show sector l+1=dir l by unfold sector;omega] at H
    exact H
  have trip (k : Fin 5) (ki : k ≠ i) (kj : k ≠ j) :
      exteriorCell V 0 R (star 0 (sector k)) := by
    obtain ⟨y,far,path⟩ := A.path k
    apply exit_ray_exterior inside far
    rw [←coord]
    refine path.mono ?_
    intro u hu
    rintro (e|mem)
    · exact (A.inside _ hu).2 e
    exact disjoint_left.mp (apart _ ki kj) mem hu
  have home : (0:Site)∈V := mem_insert _ _
  have P : Walk (V \ {0}) (starRay 0 (sector i)) (starRay 0 (sector j)) := by
    rw [←coord,←coord]
    exact walk.mono (V:=V \ {0}) fun _ h => ⟨Or.inr h,(room h).2⟩
  obtain ⟨a,b,ai,bi,aj,bj,order,diff⟩ := block
  by_cases hi : sector a ≤ sector i ∧ sector i < sector b
  · exact exterior_no_path home order (trip _ ai aj) (trip _ bi bj) hi
      (fun hj => diff (propext (iff_of_true hi hj))) P
  have hj : sector a ≤ sector j ∧ sector j < sector b :=
    by_contra fun no => diff (propext (iff_of_false hi no))
  exact exterior_no_path home order (trip _ ai aj) (trip _ bi bj) hj hi P.symm

def extended (i : Fin 5) : Set Site :=
  A.region i ∪ {x | i = 4 ∧ x = neighbor 5}

private theorem extended_disjoint {i j : Fin 5} (ne : i ≠ j) :
    Disjoint (A.extended i) (A.region j) := by
  apply disjoint_left.mpr
  rintro x (h|⟨_,rfl⟩) g
  · exact disjoint_left.mp (A.disjoint ne) h g
  have eq := neighbor_injective (A.start _ _ g (neighbor_adjacent 5))
  unfold dir at eq
  fin_cases j <;> contradiction

private theorem extended_room (rp : 1 ≤ R) (i : Fin 5) : A.extended i ⊆ shell R := by
  rintro x (h|⟨_,rfl⟩)
  · exact A.inside _ h
  exact ⟨(show latticeDist 0 (neighbor 5) = 1 from rfl).le.trans rp,by decide⟩

private theorem extended_conn (i : Fin 5) (x : Site) (hx : x ∈ A.extended i) :
    Walk (A.extended i) (spoke i) x := by
  rcases hx with h|⟨rfl,rfl⟩
  · exact (A.conn i _ h).mono subset_union_left
  exact (Walk.refl (show spoke 4 ∈ A.extended 4 from Or.inl (A.base 4))).tail
    (by norm_num [spoke,dir,neighbor,adjacent]) (Or.inr ⟨rfl,rfl⟩)

def guard (v : Fin 3) : Set Site := {x | ∀ k, ¬active v k → x ∉ A.extended k}

def track (v : Fin 3) (i : Fin 5) : Set Site :=
  {x | x ∈ shell R ∧ Seen (shell R) (spoke (left v)) (spoke (right v)) ω x ∧
    x ∈ A.guard v ∧ ω x = f i}

theorem start_track (i : Fin 5) (hi : active v i) : spoke i ∈ A.track v i := by
  refine ⟨A.inside i (A.base i),?_,?_,A.pure i _ (A.base i)⟩
  · rcases hi with rfl|rfl
    · exact Seen.left
    exact Seen.right
  intro k hk g
  exact disjoint_left.mp (A.extended_disjoint (show k ≠ i by rintro rfl; exact hk hi)) g (A.base i)

theorem active_col (diff : f (left v) ≠ f (right v)) {i j : Fin 5}
    (hi : active v i) (hj : active v j) (ne : i ≠ j) : f i ≠ f j := by
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
    first | exact (ne rfl).elim | exact diff | exact diff.symm

private theorem forbidden (rp : 1 ≤ R) (diff : f (left v) ≠ f (right v))
    {i j : Fin 5} (hi : active v i) (eq : blocked i j)
    {x q : Site} (path : Walk (A.track v i) (spoke i) x) (touch : adjacent x q) :
    q ∉ A.extended j := by
  intro qj
  let V := A.track v i ∪ A.extended j
  have room : V ⊆ shell R := union_subset (fun _ hx => hx.1) (A.extended_room rp j)
  have miss (k : Fin 5) (ki : k ≠ i) (kj : k ≠ j) : Disjoint V (A.region k) := by
    refine Disjoint.union_left (disjoint_left.mpr ?_) (A.extended_disjoint kj.symm)
    intro y hy h
    by_cases activeK : active v k
    · exact active_col diff hi activeK ki.symm (hy.2.2.2.symm.trans (A.pure _ y h))
    exact hy.2.2.1 k activeK (Or.inl h)
  apply A.no_link eq room miss
  exact ((path.mono (V:=V) subset_union_left).tail touch (Or.inr qj)).trans
    ((A.extended_conn _ _ qj).symm.mono subset_union_right)

theorem reached (rp : 1 ≤ R) (diff : f (left v) ≠ f (right v)) {x : Site}
    (hx : Seen (shell R) (spoke (left v)) (spoke (right v)) ω x) :
    ∃ i, active v i ∧ Walk (A.track v i) (spoke i) x := by
  induction hx with
  | left => exact ⟨_,Or.inl rfl,Walk.refl (A.start_track _ (Or.inl rfl))⟩
  | right => exact ⟨_,Or.inr rfl,Walk.refl (A.start_track _ (Or.inr rfl))⟩
  | @add x y w hx hy ne valid xw yw ix iy =>
    obtain ⟨i,hi,P⟩ := ix
    obtain ⟨j,hj,Q⟩ := iy
    have xi := P.target_mem.2.2.2
    have yj := Q.target_mem.2.2.2
    have ij : i ≠ j := by intro eq; exact ne (by rw [xi,yj,eq])
    have safe : w ∈ A.guard v := by
      intro k hk
      rcases choose_block v i j k hi hj ij hk with o|o
      · exact A.forbidden rp diff hi o P xw
      exact A.forbidden rp diff hj o Q yw
    have seen := Seen.add hx hy ne valid xw yw
    by_cases col : ω w = ω x
    · exact ⟨i,hi,P.tail xw ⟨valid,seen,safe,col.trans xi⟩⟩
    have wy : ω w = ω y := by
      cases a : ω w <;> cases b : ω x <;> cases c : ω y <;> simp_all
    exact ⟨j,hj,Q.tail yw ⟨valid,seen,safe,wy.trans yj⟩⟩

include A in
theorem no_extra (rp : 1 ≤ R) (diff : f (left v) ≠ f (right v))
    (x : Site) (hx : Seen (shell R) (spoke (left v)) (spoke (right v)) ω x)
    (adj : adjacent 0 x) : x = spoke (left v) ∨ x = spoke (right v) := by
  obtain ⟨i,_,p⟩ := A.reached rp diff hx
  have free := p.target_mem.2.2.1
  have choices : (∃ j : Fin 5, x = spoke j) ∨ x = neighbor 5 := by
    suffices x = spoke 0 ∨ x = spoke 1 ∨ x = spoke 2 ∨ x = spoke 3 ∨ x = spoke 4 ∨ x = neighbor 5 by
      rcases this with e|e|e|e|e|e
      · exact Or.inl ⟨_,e⟩
      · exact Or.inl ⟨_,e⟩
      · exact Or.inl ⟨_,e⟩
      · exact Or.inl ⟨_,e⟩
      · exact Or.inl ⟨_,e⟩
      exact Or.inr e
    obtain ⟨a,b⟩ := x
    simp [adjacent,abs_eq_max_neg] at adj
    norm_num [spoke,dir,neighbor]
    omega
  rcases choices with ⟨j,rfl⟩|extra
  · have act : active v j := by
      by_contra miss
      exact free j miss (Or.inl (A.base j))
    exact act.imp (congrArg spoke) (congrArg spoke)
  exact (free 4 (by fin_cases v <;> decide) (Or.inr ⟨rfl,extra⟩)).elim

end Star
#print axioms Star.reached
end KiwiLean.R404.Triangular.Five
