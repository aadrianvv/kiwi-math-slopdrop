import KiwiLean.R412.SearchCircuitOps
import Mathlib.Data.Finset.Max

/-! Literal minimum/maximum scans of the available records. A genuinely
empty set invokes its specified fallback; a nonempty one returns a stored
value from the set. Cursor scans allow duplicate printed occurrences. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
variable {α : Type}

def pickQ (hi : Bool) (a b : Fraction) := if hi then highQ a b else lowQ a b
def Ahead (hi : Bool) (a b : ℚ) : Prop := if hi then b≤a else a≤b
theorem ahead_refl (h : Bool) (a : ℚ) : Ahead h a a := by cases h <;>exact le_rfl
theorem ahead_trans {h : Bool} {a b c : ℚ} (u : Ahead h a b) (v : Ahead h b c) : Ahead h a c := by
  cases h with | false=>exact u.trans v | true=>exact v.trans u

theorem pickQ_spec (h : Bool) {a b : Fraction} (av : a.valid) (bv : b.valid) :
    ((pickQ h a b).1=a ∨ (pickQ h a b).1=b) ∧
    Ahead h (pickQ h a b).1.read a.read ∧ Ahead h (pickQ h a b).1.read b.read := by
  cases h with
  | false=>obtain ⟨v,e⟩:=lowQ_read av bv
           exact ⟨e,by change (lowQ _ _).1.read≤_;rw [v];exact min_le_left ..,
             by change (lowQ _ _).1.read≤_;rw [v];exact min_le_right ..⟩
  | true=>obtain ⟨v,e⟩:=highQ_read av bv
          exact ⟨e,by change _≤(highQ _ _).1.read;rw [v];exact le_max_left ..,
             by change _≤(highQ _ _).1.read;rw [v];exact le_max_right ..⟩

def compete (hi : Bool) (a : Fraction) : List Fraction→Fraction×ℕ
  | []=>(a,1)
  | z::l=>let t:=compete hi a l;let v:=pickQ hi z t.1
          (v.1,t.2+v.2+3)

theorem compete_attains (h : Bool) (a : Fraction) (l : List Fraction)
    (A : a.valid) (W : ∀z∈l,z.valid) :
    (compete h a l).1∈a::l ∧ ∀z∈a::l,Ahead h (compete h a l).1.read z.read := by
  induction l with
  | nil=>simp [compete,ahead_refl]
  | cons z r ih=>
    let t:=compete h a r
    obtain ⟨m,e⟩:=ih (fun u hu=>W u (List.mem_cons_of_mem _ hu))
    have Z:=W z List.mem_cons_self
    have V : t.1.valid := (List.mem_cons.mp m).elim (fun E=>E ▸ A) (W _ ∘ List.mem_cons_of_mem _)
    obtain ⟨sel,p,q⟩:=pickQ_spec h Z V
    constructor
    · change (pickQ h z t.1).1∈a::z::r
      rcases sel with eq|eq
      · rw [eq];simp
      rw [eq];rcases List.mem_cons.mp m with u|u
      · exact List.mem_cons.mpr (.inl u)
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ u)
    intro x hx;change Ahead h (pickQ h z t.1).1.read x.read
    rcases List.mem_cons.mp hx with k|k
    · exact ahead_trans q (e x (List.mem_cons.mpr (.inl k)))
    rcases List.mem_cons.mp k with k|k
    · exact k ▸ p
    exact ahead_trans q (e x (List.mem_cons_of_mem _ k))

theorem compete_work (h : Bool) (a : Fraction) (l : List Fraction)
    (w : ℕ) (A : a.valid ∧ a.width≤w) (W : ∀z∈l,z.valid ∧ z.width≤w) :
    (compete h a l).2≤1+l.length*(cmpCap w+3) := by
  induction l with
  | nil=>simp [compete]
  | cons z r ih=>
    let t:=compete h a r;let p:=pickQ h z t.1
    have Q (x) (hx:x∈r) := W x (List.mem_cons_of_mem _ hx)
    have m:=(compete_attains h a r A.1 (fun x hx=>(Q x hx).1)).1
    have tw : t.1.width≤w := (List.mem_cons.mp m).elim (fun E=>E ▸ A.2) (fun u=>(Q _ u).2)
    have zz:=select_cost (W z List.mem_cons_self).2 tw
    have C : p.2≤cmpCap w := by cases h with | false=>exact zz.1 | true=>exact zz.2
    have T : t.2≤_ := ih Q
    change t.2+p.2+3≤1+(r.length+1)*(cmpCap w+3)
    rw [Nat.succ_mul];omega

def extreme (h : Bool) (fallback : Unit→Fraction×ℕ) (f : α→Fraction×ℕ) : List α→Fraction×ℕ
  | []=>let b:=fallback ();(b.1,b.2+2)
  | i::l=>let b:=f i;let q:=gather f l;let v:=compete h b.1 q.1
          (v.1,b.2+q.2+v.2+4)

theorem extreme_nonempty (h : Bool) (fallback : Unit→Fraction×ℕ) (f : α→Fraction×ℕ)
    (i : α) (l : List α) (H : ∀x∈i::l,(f x).1.valid) :
    ∃z∈i::l,(extreme h fallback f (i::l)).1=(f z).1 ∧
      ∀x∈i::l,Ahead h (extreme h fallback f (i::l)).1.read (f x).1.read := by
  let v:=gather f l
  have P (u) (hu : u∈v.1) : u.valid := by
    rw [show v.1=l.map (fun x=>(f x).1) from gather_rows ..,List.mem_map] at hu
    obtain ⟨x,hx,rfl⟩:=hu;exact H x (List.mem_cons_of_mem _ hx)
  obtain ⟨m,Q⟩:=compete_attains h (f i).1 v.1 (H i List.mem_cons_self) P
  have F : (f i).1::v.1=(i::l).map (fun x=>(f x).1) := by rw [show v.1=l.map _ from gather_rows ..];rfl
  rw [F,List.mem_map] at m
  obtain ⟨z,hz,eq⟩:=m
  refine ⟨z,hz,eq.symm,?_⟩
  intro x hx;apply Q;rw [F];exact List.mem_map.mpr ⟨x,hx,rfl⟩

def extentCap (L w c : ℕ) := c+(1+L*(c+3))+(1+L*(cmpCap w+3))+4

theorem extreme_work (h : Bool) (fallback : Unit→Fraction×ℕ) (f : α→Fraction×ℕ)
    (l : List α) (w c : ℕ) (b : (fallback ()).2≤c)
    (H : ∀x∈l,(f x).1.valid ∧ (f x).1.width≤w ∧ (f x).2≤c) :
    (extreme h fallback f l).2≤extentCap l.length w c := by
  cases l with
  | nil=>change (fallback ()).2+2≤_;unfold extentCap;omega
  | cons i l=>
    let q:=gather f l
    have ih:=H i List.mem_cons_self
    have HL (x) (hx:x∈l) := H x (List.mem_cons_of_mem _ hx)
    have P (u) (hu:u∈q.1) : u.valid ∧ u.width≤w := by
      rw [show q.1=l.map _ from gather_rows ..,List.mem_map] at hu
      obtain ⟨x,hx,rfl⟩:=hu;exact ⟨(HL x hx).1,(HL x hx).2.1⟩
    have C:=compete_work h (f i).1 q.1 w ⟨ih.1,ih.2.1⟩ P
    have L : q.1.length=l.length := by simp [q,gather_rows]
    rw [L] at C
    have V:=gather_cost f l c (fun x hx=>(HL x hx).2.2)
    change (f i).2+q.2+(compete _ _ q.1).2+4≤_
    apply Nat.add_le_add_right ((Nat.add_le_add (Nat.add_le_add ih.2.2 V) C).trans _) 4
    dsimp only [extentCap,List.length_cons];gcongr <;>omega

#print axioms compete_attains
#print axioms extreme_nonempty
#print axioms extreme_work
end KiwiLean.R412.BitWork
