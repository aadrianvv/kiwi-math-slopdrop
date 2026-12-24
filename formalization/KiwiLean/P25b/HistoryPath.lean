import KiwiLean.P25b.FiniteHistory

/-! R408 §6. Construct the finite records from a prefix of a path.
The update step permits different continuations of a common prefix. -/
noncomputable section
namespace KiwiLean.P25b.Surgery
open Forward
set_option autoImplicit false

variable {M : Type*} [Monoid M] {Q : Finset M} {p q : Path M} {n : ℕ}

structure Prefix (Q : Finset M) (p : Path M) (n : ℕ) : Prop where
  unit : ∀ i, i ≤ n → p.seg i i = 1
  mem : ∀ i j, i ≤ j → j ≤ n → p.seg i j ∈ Q

def Clear (f : ℕ → ℕ) (k i n : ℕ) := ∀ t, i ≤ t → t ≤ n → k ≤ f t

def stamp (F : Restricted (Q : Set M)) (a : Prefix Q p n) : Stamp Q F.bound where
  level := ⟨F.level p n,F.bounded p n⟩
  all := {x | ∃ i, i ≤ n ∧ p.seg i n = x}
  pending k := {x | ∃ i, i < n ∧ F.level p i = k.val ∧ Clear (F.level p) k i n ∧ p.seg i n = x}
  history k := {x | ∃ i j, i < j ∧ j ≤ n ∧ F.level p i = k.val ∧ F.level p j = k.val ∧
    Clear (F.level p) k i n ∧ p.seg i j = x}
  self := ⟨n,le_rfl,a.unit n le_rfl⟩
  all_mem := by rintro _ ⟨i,l,rfl⟩; exact a.mem i n l le_rfl
  pending_mem := by rintro _ _ ⟨i,l,_,_,rfl⟩; exact a.mem i n l.le le_rfl
  history_mem := by rintro _ _ ⟨i,j,l,u,_,_,_,rfl⟩; exact a.mem i j l.le u
  finish := by
    rintro _ ⟨i,l,h,c,rfl⟩
    exact ⟨i,n,l,le_rfl,h,rfl,c,rfl⟩
  absorbs := by
    rintro k _ ⟨i,j,ij,jn,ik,jk,h,rfl⟩ _ ⟨u,v,uv,vn,uk,vk,g,rfl⟩
    refine F.sound p (min i u) n (fun x y _ xy yn => a.mem x y xy.le yn)
      k i j u v ?_ ⟨by omega,by omega,ik⟩ ⟨by omega,jn,jk⟩
      ⟨by omega,by omega,uk⟩ ⟨by omega,vn,vk⟩ ij uv
    intro t l r
    rcases (show i ≤ t ∨ u ≤ t by omega) with it|ut
    · exact h t it r
    exact g t ut r

theorem stamp_step (F : Restricted (Q : Set M)) (a : Prefix Q p n)
    (b : Prefix Q q (n+1)) (ag : Agree p q n) :
    Step (stamp F a) (stamp F b) (q.seg n (n+1)) := by
  intro k l r
  have eq (i) (le : i ≤ n) : F.level p i = F.level q i :=
    F.online (fun x y xy yi => ag x y xy (yi.trans le))
  have extend {i} (h : Clear (F.level p) k i n) : Clear (F.level q) k i (n+1) := by
    intro t it tn
    rcases tn.eq_or_lt with rfl|lt
    · exact r
    rw [← eq t (by omega)]
    exact h t it (by omega)
  constructor
  · rintro _ ⟨i,hi,rfl⟩
    exact ⟨i,by omega,by rw [ag _ _ hi le_rfl,q.add hi (Nat.le_succ n)]⟩
  · rintro _ ⟨i,j,ij,jn,ik,jk,h,rfl⟩
    exact ⟨i,j,ij,by omega,(eq i (by omega)).symm.trans ik,(eq j jn).symm.trans jk,
      extend h,(ag _ _ ij.le jn).symm⟩
  · rintro _ ⟨i,hi,ik,h,rfl⟩
    exact ⟨i,by omega,(eq i hi.le).symm.trans ik,extend h,
      by rw [ag _ _ hi.le le_rfl,q.add hi.le (Nat.le_succ n)]⟩
  intro same
  refine ⟨n,by omega,(eq n le_rfl).symm.trans (congrArg Fin.val same),extend ?_,rfl⟩
  intro t lo up
  rw [le_antisymm up lo]
  exact l

#print axioms stamp_step
end KiwiLean.P25b.Surgery
