import KiwiLean.R412.SearchOrdinalKernel
import KiwiLean.R412.PriceSubmit

/-! No matrix-inspection counter enters the physical submission. Every field
that actually changes a winner, its placement or its price is retained in
the projected computation, even on hard rejection and randomized retry. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 220000
namespace KiwiLean.R412.Perturbation.Exact.Blueprint
open Adaptive Adaptive.ExactLP Bump Bump.Exact PrivateGrid Routing Shifts.Exact
open Stretch.Cone.Run Routing.Scheme.Catalogue.Junctions
variable {X I E A F Λ L ι V : Type} {Y Z : Type}
  [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E] [Fintype Λ]
  [Fintype ι] [DecidableEq ι] [Fintype F] [DecidableEq F] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z] [Fintype V] [DecidableEq V]
  {M N m l k T t : ℕ} {n : E→ℕ}
  (J : Blueprint X E A F Z) (W : Menu X I E Λ) (B : Tables X I L E N m n)
  (P : System ι m) (o : List ι) (b : ℕ) (x : X) (aux : Finset X)
  (D : Diagram Y F) (v : Y→X ⊕ Z) (g : Adj V) (f : V→X ⊕ Z)

private def withCount (s:Accepted X E M m l k) (c:ℕ):Accepted X E M m l k :=
  {s with report:={s.report with charge:=c}}

private theorem locate_count (a:Accepted X E M m l k) (c:ℕ) (port:E→X→Bool) (name:A→Name X E)
    (x:X) (l:List A):(withCount a c).locate port name x l=a.locate port name x l:=by
  induction l with
  | nil=>rfl
  | cons p l ih=>
    have h:(withCount a c).candidate port name x p=a.candidate port name x p:=rfl
    simp only [Accepted.locate,h,ih]

private theorem display_count (a:Accepted X E M m l k) (c:ℕ) (port:E→X→Bool) (name:A→Name X E)
    (l:List A):(withCount a c).display port name l=a.display port name l:=by
  unfold Accepted.display; simp only [locate_count];rfl

theorem examine_counter (a : Accepted X E M m l k) (c : ℕ) :
    J.examine W B D v g f {a with report:={a.report with charge:=c}}=J.examine W B D v g f a :=by
  let a' := withCount a c
  have E:J.orders W B a'=J.orders W B a:=by
    funext e;unfold orders;change (Lane.ofDisplay ((withCount a c).display _ _ _) _ _ _ _ _ _).greedy _=_
    rw [display_count];rfl
  have F:J.result W B a'=J.result W B a:=by unfold result;rw [E]
  change ((J.result W B a').verify D v g f _).map _=_
  rw [F]
  exact congrArg (Option.map (fun q=>(J.result W B a,q))) rfl

def finalAnswer (s : Option (Report X E M m)) (p : Option (Paint X l M)) (σ : Slots X E l M→Fin k) :=
  (W.tryFinal B aux s p σ).map (fun y=>y.bind (J.examine W B D v g f))

theorem finalAnswer_counter (s : Report X E M m) (p : Option (Paint X l M)) (σ : Slots X E l M→Fin k) (c : ℕ) :
    J.finalAnswer W B aux D v g f (some {s with charge:=c}) p σ=J.finalAnswer W B aux D v g f (some s) p σ := by
  cases p with
  | none=>rfl
  | some p=>
    let a:=W.bins B aux s l
    have e : W.bins B aux {s with charge:=c} l=a := rfl
    simp only [finalAnswer,Menu.tryFinal,Menu.tryGrid,e]
    change (if W.extras=aux.card ∧ a.permit l M k=true then if a.crowded p σ then none else
      some (some (⟨{s with charge:=c},p,σ⟩:Accepted X E M m l k)) else some none).map _ =
      (if W.extras=aux.card ∧ a.permit l M k=true then if a.crowded p σ then none else
        some (some (⟨s,p,σ⟩:Accepted X E M m l k)) else some none).map _
    split
    · split
      · rfl
      exact congrArg some (J.examine_counter W B D v g f (⟨s,p,σ⟩:Accepted X E M m l k) c)
    rfl

def afterPaint (hm : 0<M) (s : Option (Report X E M m)) (p : Blocks X l M t) (σ : Slots X E l M→Fin k) :=
  (Menu.tryPaint B hm s p).bind (fun c=>J.finalAnswer W B aux D v g f s c σ)

theorem afterPaint_counter (hm : 0<M) (s : Report X E M m) (p : Blocks X l M t) (σ : Slots X E l M→Fin k) (c : ℕ) :
    J.afterPaint W B aux D v g f hm (some {s with charge:=c}) p σ=J.afterPaint W B aux D v g f hm (some s) p σ := by
  unfold afterPaint
  have E : Menu.tryPaint B hm (some {s with charge:=c}) p=Menu.tryPaint B hm (some s) p := rfl
  rw [E]
  cases h : Menu.tryPaint B hm (some s) p with
  | none=>rfl
  | some z=>exact J.finalAnswer_counter W B aux D v g f s z σ c

def outputObserved (hm : 0<M) (s : Guarded (Point m×Option (Stage X M)))
    (p : Blocks X l M t) (σ : Slots X E l M→Fin k) :=
  s.bind fun z=>J.afterPaint W B aux D v g f hm
    (z.bind fun u=>u.2.map (W.report B l ⟨u.1,u.2,0⟩)) p σ

private theorem postBind {α β γ : Type} (x : Option α) (h : α→Option β) (o : β→γ) :
    (x.bind h).map o=x.bind (fun a=>(h a).map o) := by cases x <;>rfl

theorem submit_projection (hm : 0<M) (u : Supply X E M N m l k T t) :
    J.submit W B P o b x aux D v g f hm u =
      J.outputObserved W B aux D v g f hm
        ((RandomClock.guarded P o b B.coor B.vertices (B.kit M) x hm T u.1).map (Option.map observeProgress))
          u.2.1 u.2.2 := by
  unfold submit Menu.guarded Menu.tryGenerate outputObserved
  simp only [postBind]
  cases h : RandomClock.guarded P o b B.coor B.vertices (B.kit M) x hm T u.1 with
  | none=>rfl
  | some z=>
    cases z with
    | none=>rfl
    | some z=>
      rcases z with ⟨y,r,c⟩
      cases r with
      | none=>rfl
      | some a=>
        let s:=W.report B l ⟨y,some a,c⟩ a
        exact (J.afterPaint_counter W B aux D v g f hm s u.2.1 u.2.2 0).symm

theorem submit_ordinal (cover : ∀j,j∈o) (box : P.box) (hb : P.bits b)
    (hm : 0<M) (u : Supply X E M N m l k T t) :
    let S:=ordinalRows P o
    let ids:=List.finRange o.length
    J.submit W B P o b x aux D v g f hm u =
      J.outputObserved W B aux D v g f hm (RandomClock.ordinalEngine (decision S ids b) (oracle S ids b)
        B.coor B.vertices (B.kit M) x hm T u.1) u.2.1 u.2.2 := by
  rw [submit_projection,RandomClock.readOrdinalGuard P o cover b box hb]

#print axioms examine_counter
#print axioms afterPaint_counter
#print axioms submit_projection
#print axioms submit_ordinal
end KiwiLean.R412.Perturbation.Exact.Blueprint
