import KiwiLean.R404.FiveGuard
import KiwiLean.R404.ExteriorToggle

/-! Any three-white two-black order can be made alternating after
deleting either one of a specified pair of white arms. At most one
explored interface and one global colour reversal are required. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Five
open Set Clock Function
open Switch (shell Seen)
open KiwiLean.R398 (flipColors)
open scoped Classical

variable {R : ℕ} {ω : Config} {v : Fin 3} {f : Fin 5 → Bool}

def balanced (f : Fin 5 → Bool) : Prop := (Finset.univ.filter (fun i => f i = true)).card = 3

def alternatingAfter (f : Fin 5 → Bool) (i : Fin 5) : Prop :=
  f i = true ∧ ∃ c : Bool, ∀ j : Fin 4, f (i.succAbove j) = parityColor c j

def regular (f : Fin 5 → Bool) : Prop :=
  ∃ i j : Fin 5, i ≠ j ∧ alternatingAfter f i ∧ alternatingAfter f j

def exchange (f : Fin 5 → Bool) (v : Fin 3) (i : Fin 5) :=
  if active v i then !(f i) else f i

private instance decBal (f : Fin 5 → Bool) : Decidable (balanced f) := by
  unfold balanced; infer_instance

private instance decAfter (f : Fin 5 → Bool) (i : Fin 5) : Decidable (alternatingAfter f i) := by
  unfold alternatingAfter; infer_instance

private instance decReg (f : Fin 5 → Bool) : Decidable (regular f) := by
  unfold regular; infer_instance

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem classify (f : Fin 5 → Bool) (good : balanced f) :
    regular f ∨ ∃ v, f (left v) ≠ f (right v) ∧ regular (exchange f v) := by
  have check : ∀ a b c d e : Bool, let g := ![a,b,c,d,e]; balanced g →
      regular g ∨ ∃ v, g (left v) ≠ g (right v) ∧ regular (exchange g v) := by decide
  have h := check (f 0) (f 1) (f 2) (f 3) (f 4)
  have eq : ![f 0,f 1,f 2,f 3,f 4] = f := by funext i; fin_cases i <;> rfl
  rw [eq] at h
  exact h good

structure Arms (R : ℕ) (ω : Config) (f : Fin 5 → Bool) where
  region : Fin 5 → Set Site
  disjoint : Pairwise (Disjoint on region)
  inside : ∀ i, region i ⊆ shell R
  pure : ∀ i, ∀ x ∈ region i, ω x = f i
  path : ∀ i, ∃ t, latticeDist 0 t = R ∧ Walk (region i) (spoke i) t

def target (R : ℕ) := {ω | ∃ f, regular f ∧ Nonempty (Arms R ω f)}

def mixed (R : ℕ) := {ω | ∃ f, balanced f ∧ Nonempty (Star R ω f)}

def toggle (R : ℕ) (v : Fin 3) := Switch.reverseFree (shell R) (spoke (left v)) (spoke (right v))

private theorem boundary (rp : 2 ≤ R)
    (col : ω (spoke (left v)) ≠ ω (spoke (right v)))
    (alone : ∀ x, Seen (shell R) (spoke (left v)) (spoke (right v)) ω x →
      adjacent 0 x → x = spoke (left v) ∨ x = spoke (right v)) :
    ∃ x y, Seen (shell R) (spoke (left v)) (spoke (right v)) ω x ∧
      Seen (shell R) (spoke (left v)) (spoke (right v)) ω y ∧
      latticeDist 0 x = R ∧ latticeDist 0 y = R ∧ ω x ≠ ω y := by
  fin_cases v
  · exact Switch.boundary_pair (v:=false) rp col alone
  · exact Switch.boundary_pair (v:=true) rp col alone
  refine Switch.boundary_pair_at (root:=vEdge (-1) 0) ⟨rfl,rfl⟩ ?_ ?_ col alone
  · rw [hexParity_odd_of_two _ (a:=(-1,0,false)) (b:=(-2,0,true)) rfl (by simp)]
    right
    simp [Switch.mem_faces,hexFaceSites,faceSites,shell,boxAround,latticeDist,siteRadius]
    omega
  rintro ⟨i,j,a⟩ h k
  cases a <;> norm_num [cutEdgeStart,cutEdgeEnd,spoke,left,right,dir,vEdge,neighbor] at h k ⊢ <;> omega

namespace Star
variable (A : Star R ω f)

theorem escaped (rp : 2 ≤ R) (diff : f (left v) ≠ f (right v))
    {i : Fin 5} (hi : active v i) :
    ∃ x, latticeDist 0 x = R ∧ Walk (A.track v i) (spoke i) x := by
  have d : ω (spoke (left v)) ≠ ω (spoke (right v)) := by
    rwa [A.pure _ _ (A.base _),A.pure _ _ (A.base _)]
  obtain ⟨x,y,hx,hy,rx,ry,ne⟩ := boundary rp d (A.no_extra (by omega) diff)
  obtain ⟨j,hj,P⟩ := A.reached (by omega) diff hx
  obtain ⟨k,hk,Q⟩ := A.reached (by omega) diff hy
  by_cases same : i = j
  · subst i; exact ⟨x,rx,P⟩
  have eq : i = k := by
    by_contra miss
    have jk : j = k := by unfold active at *; grind
    exact ne (P.target_mem.2.2.2.trans ((congrArg f jk).trans Q.target_mem.2.2.2.symm))
  subst i
  exact ⟨y,ry,Q⟩

private def part (v : Fin 3) (i : Fin 5) := if active v i then A.track v i else A.region i

include A in
theorem switched (rp : 2 ≤ R) (diff : f (left v) ≠ f (right v)) :
    Nonempty (Arms R (flipColors (toggle R v ω)) (exchange f v)) := by
  have apart {i j : Fin 5} (hi : active v i) (hj : ¬active v j) :
      Disjoint (A.track v i) (A.region j) :=
    disjoint_left.mpr fun _ h h' => h.2.2.1 j hj (Or.inl h')
  refine ⟨⟨A.part v,?_,?_,?_,?_⟩⟩
  · intro i j ne
    change Disjoint (A.part v i) (A.part v j)
    unfold part
    split <;> split
    · rename_i hi hj
      exact disjoint_left.mpr fun _ h h' =>
        active_col diff hi hj ne (h.2.2.2.symm.trans h'.2.2.2)
    · exact apart ‹_› ‹_›
    · exact (apart ‹_› ‹_›).symm
    exact A.disjoint ne
  · intro i
    unfold part
    split
    · exact fun _ h => h.1
    exact A.inside _
  · intro i x hx
    by_cases act : active v i
    · have h : x ∈ A.track v i := by simpa only [part,ite_eq_left act] using hx
      simp only [flipColors,toggle,Switch.reverseFree,ite_eq_left h.2.1,h.2.2.2,exchange,ite_eq_left act]
    have h : x ∈ A.region i := by simpa only [part,ite_eq_right act] using hx
    have out : ¬Seen (shell R) (spoke (left v)) (spoke (right v)) ω x := by
      intro seen
      obtain ⟨_,_,p⟩ := A.reached (by omega) diff seen
      exact p.target_mem.2.2.1 i act (Or.inl h)
    simp only [flipColors,toggle,Switch.reverseFree,ite_eq_right out,Bool.not_not,
      A.pure i x h,exchange,ite_eq_right act]
  intro i
  unfold part
  split
  · exact A.escaped rp diff ‹_›
  exact A.path _

end Star

theorem cover (rp : 2 ≤ R) (yes : ω ∈ mixed R) :
    ω ∈ target R ∨ ∃ v : Fin 3, flipColors (toggle R v ω) ∈ target R := by
  obtain ⟨f,bal,⟨A⟩⟩ := yes
  rcases classify f bal with reg | ⟨v,diff,order⟩
  · exact .inl ⟨f,reg,⟨⟨A.region,A.disjoint,A.inside,A.pure,A.path⟩⟩⟩
  exact .inr ⟨v,_,order,A.switched rp diff⟩

#print axioms cover
end KiwiLean.R404.Triangular.Five
