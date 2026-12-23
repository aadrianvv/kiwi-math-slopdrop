import KiwiLean.R412.PriceCheck

/-! Materialize every target ribbon once, by walking adjacent entries in
its printed list. The resulting integer edge store covers precisely the
undirected arcs that the final verifier prices. Its size, and the work to
look up a toll, depend on the *printed* list lengths, not on the number of
walks in the subdivision. -/
set_option autoImplicit false
set_option maxHeartbeats 350000
open Finset
namespace KiwiLean.R412.Routing.Frame.Stored
variable {X F Y : Type} (Z : Frame X F)

def consecutive : List X → List (X×X)
  | [] => []
  | x::xs => match xs with
    | [] => []
    | y::_ => (x,y)::consecutive xs

theorem consecutive_iff (x y : X) (p : List X) :
    (x,y) ∈ consecutive p ↔ [x,y] <:+: p := by
  induction p with
  | nil => simp [consecutive]
  | cons a s ih =>
    cases s with
    | nil =>
      simp only [consecutive,List.not_mem_nil,false_iff]
      intro h; have h₀ := h.length_le; simp at h₀
    | cons b s =>
      change (x,y) ∈ (a,b)::consecutive (b::s) ↔ _
      rw [List.mem_cons,ih]
      constructor
      · rintro (eq|⟨k,t,h⟩)
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
          exact ⟨[],s,rfl⟩
        exact ⟨a::k,t,congrArg (a::·) h⟩
      rintro ⟨k,t,h⟩
      cases k with
      | nil =>
        simp only [List.nil_append,List.cons_append,List.nil_append,List.cons.injEq] at h
        exact .inl (Prod.ext h.1 h.2.1)
      | cons u k =>
        simp only [List.cons_append,List.cons.injEq] at h
        exact .inr ⟨k,t,h.2⟩

theorem consecutive_count (p : List X) : (consecutive p).length ≤ p.length := by
  induction p with
  | nil => rfl
  | cons a s ih => cases s with
    | nil => exact Nat.zero_le _
    | cons b t => exact Nat.succ_le_succ ih

def direct (fs : List F) := fs.flatMap fun f => (consecutive (Z.path f)).map
  fun p => (p.1,p.2,Z.fee f p.1 p.2)

def arcs (fs : List F) :=
  let d := direct Z fs
  d++d.map (fun p => (p.2.1,p.1,p.2.2))

theorem direct_iff (fs : List F) (all : ∀ f,f ∈ fs) (u v : X) (c : ℕ) :
    (u,v,c) ∈ direct Z fs ↔ Z.net u v c := by
  simp only [direct,List.mem_flatMap,List.mem_map,all,true_and]
  constructor
  · rintro ⟨f,⟨x,y⟩,hp,h⟩
    change (x,y,Z.fee f x y)=(u,v,c) at h
    have ex : x=u := congrArg Prod.fst h
    have ey : y=v := congrArg (fun a : X×X×ℕ => a.2.1) h
    have ec : Z.fee f x y=c := congrArg (fun a : X×X×ℕ => a.2.2) h
    subst u; subst v; subst c
    exact ⟨f,(consecutive_iff _ _ _).mp hp,rfl⟩
  rintro ⟨f,h,rfl⟩
  exact ⟨f,⟨u,v⟩,(consecutive_iff _ _ _).mpr h,rfl⟩

theorem arcs_iff (fs : List F) (all : ∀ f,f ∈ fs) (u v : X) (c : ℕ) :
    (u,v,c) ∈ arcs Z fs ↔ Arc Z.net u v c := by
  simp only [arcs,List.mem_append,List.mem_map]
  apply or_congr (direct_iff Z fs all _ _ _)
  constructor
  · rintro ⟨⟨y,x,n⟩,h,he⟩
    change (x,y,n)=(u,v,c) at he
    have ex : x=u := congrArg Prod.fst he
    have ey : y=v := congrArg (fun a : X×X×ℕ => a.2.1) he
    have ec : n=c := congrArg (fun a : X×X×ℕ => a.2.2) he
    subst u; subst v; subst c
    exact (direct_iff Z fs all _ _ _).mp h
  intro h; exact ⟨⟨v,u,c⟩,(direct_iff Z fs all _ _ _).mpr h,rfl⟩

theorem arcs_length (fs : List F) (q : ℕ) (bound : ∀ f,(Z.path f).length ≤ q) :
    (arcs Z fs).length ≤ 2*(fs.length*q) := by
  have hh (t : List F) : (direct Z t).length ≤ t.length*q := by
    induction t with
    | nil => simp [direct]
    | cons f t ih =>
      change (_ ++ direct Z t).length ≤ _
      simp only [List.length_append,List.length_map,List.length_cons,Nat.succ_mul]
      exact (Nat.add_le_add ((consecutive_count _).trans (bound f)) ih).trans_eq (Nat.add_comm ..)
  simpa only [arcs,List.length_append,List.length_map,two_mul] using Nat.add_le_add (hh fs) (hh fs)

variable [Fintype F] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [DecidableEq F]

theorem fixed_size (D : Diagram Y F) (v : Y → X) (ok : Z.fixed D v=true) (fs : List F) :
    (arcs Z fs).length ≤ 2*(fs.length*(Fintype.card X+2)) := by
  apply arcs_length
  obtain ⟨S,_,he⟩ := (Z.fixed_iff D v).mp ok
  intro f
  rw [←he,Diagram.Split.path]
  have h : (S.inner f).length ≤ Fintype.card X :=
    (List.toFinset_card_of_nodup (S.simple f)) ▸ card_le_univ (S.inner f).toFinset
  simp only [List.length_cons,List.length_append,List.length_nil]
  omega

#print axioms arcs_iff
#print axioms fixed_size
end KiwiLean.R412.Routing.Frame.Stored
