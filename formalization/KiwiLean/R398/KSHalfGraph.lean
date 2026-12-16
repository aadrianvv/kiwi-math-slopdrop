import Mathlib.Data.ZMod.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic

/-! The finite half-edge parity space underlying the KS observable.
Every path toggle is an exact equivalence between the appropriate
uniform disorder fibres. -/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.KS

open Set
open scoped BigOperators Classical
noncomputable section

/-- A finite undirected edge incidence structure, with endpoint order
used only to write sums. The vertices include the mid-edges. -/
structure HalfGraph (V E : Type*) where
  left : E → V
  right : E → V
  proper : ∀ e, left e ≠ right e

namespace HalfGraph

variable {V E : Type*} (g : HalfGraph V E)

def Incident (x : V) (e : E) : Prop := g.left e=x ∨ g.right e=x

def Joins (e : E) (x y : V) : Prop :=
  (g.left e=x ∧ g.right e=y) ∨ (g.left e=y ∧ g.right e=x)

theorem joins_symm {e : E} {x y : V} (h : g.Joins e x y) : g.Joins e y x :=
  h.symm

theorem joins_ne {e : E} {x y : V} (h : g.Joins e x y) : x ≠ y := by
  intro xy
  rcases h with ⟨l,r⟩|⟨l,r⟩
  · exact g.proper e (l.trans (xy.trans r.symm))
  · exact g.proper e (l.trans (xy.symm.trans r.symm))

theorem joins_incident {e : E} {x y : V} (h : g.Joins e x y) :
    g.Incident x e ∧ g.Incident y e := by
  rcases h with ⟨l,r⟩|⟨l,r⟩
  · exact ⟨Or.inl l,Or.inr r⟩
  · exact ⟨Or.inr r,Or.inl l⟩

theorem otherEnd_unique {e : E} {x y z : V}
    (h : g.Joins e x y) (k : g.Joins e x z) : y=z := by
  rcases h with ⟨l,r⟩|⟨l,r⟩ <;> rcases k with ⟨l',r'⟩|⟨l',r'⟩
  · exact r.symm.trans r'
  · exact (g.proper e (l.trans r'.symm)).elim
  · exact (g.proper e (l'.trans r.symm)).elim
  · exact l.symm.trans l'

def picked (σ : E → ZMod 2) (x : V) (e : E) : Prop :=
  g.Incident x e ∧ σ e=1

def selected (σ : E → ZMod 2) : SimpleGraph V where
  Adj x y := ∃ e, g.Joins e x y ∧ σ e=1
  symm := ⟨by rintro x y ⟨e,h,s⟩; exact ⟨e,g.joins_symm h,s⟩⟩
  loopless := ⟨by rintro x ⟨e,h,_⟩; exact g.joins_ne h rfl⟩

variable [Fintype E]

def pickedSet (σ : E → ZMod 2) (x : V) : Finset E :=
  Finset.univ.filter (g.picked σ x)

def selectedDegree (σ : E → ZMod 2) (x : V) : ℕ := (g.pickedSet σ x).card

def hostDegree (x : V) : ℕ := (Finset.univ.filter (g.Incident x)).card

theorem picked_iff_mem {σ : E → ZMod 2} {x : V} {e : E} :
    g.picked σ x e ↔ e ∈ g.pickedSet σ x := by simp [pickedSet]

theorem selectedDegree_le_host (σ : E → ZMod 2) (x : V) :
    g.selectedDegree σ x ≤ g.hostDegree x := by
  apply Finset.card_le_card
  intro e he
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(g.picked_iff_mem.mpr he).1⟩

def boundary (σ : E → ZMod 2) (x : V) : ZMod 2 :=
  ∑ e, if g.Incident x e then σ e else 0

theorem boundary_add (σ τ : E → ZMod 2) :
    g.boundary (σ+τ) = g.boundary σ + g.boundary τ := by
  funext x
  simp only [boundary,Pi.add_apply,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e _ => by by_cases h : g.Incident x e <;> simp [h]

theorem boundary_zero : g.boundary (0 : E → ZMod 2) = 0 := by
  funext x
  simp [boundary]

theorem bit_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by
  fin_cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem bit_fun_add_self {X : Type*} (b : X → ZMod 2) : b+b=0 := by
  funext x
  exact ZModModule.add_self (b x)

theorem boundary_eq_degree (σ : E → ZMod 2) (x : V) :
    g.boundary σ x = (g.selectedDegree σ x : ZMod 2) := by
  rw [selectedDegree,Finset.card_eq_sum_ones]
  push_cast
  rw [pickedSet,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  unfold picked
  rcases bit_cases (σ e) with h|h <;> by_cases he : g.Incident x e <;> simp [h,he]

theorem unmarked_degree {σ : E → ZMod 2} {x : V} (host : g.hostDegree x ≤ 3) (hz : g.boundary σ x = 0) :
    g.selectedDegree σ x ≤ 2 := by
  have hh := (g.selectedDegree_le_host σ x).trans host
  have he := congrArg ZMod.val ((g.boundary_eq_degree σ x).symm.trans hz)
  rw [ZMod.val_natCast,ZMod.val_zero] at he
  omega

theorem marked_degree {σ : E → ZMod 2} {x : V} (host : g.hostDegree x ≤ 2) (hz : g.boundary σ x = 1) :
    g.selectedDegree σ x = 1 := by
  have hh := (g.selectedDegree_le_host σ x).trans host
  have he := congrArg ZMod.val ((g.boundary_eq_degree σ x).symm.trans hz)
  rw [ZMod.val_natCast,ZMod.val_one_eq_one_mod] at he
  omega

end HalfGraph

def pointBit {V : Type*} (x : V) : V → ZMod 2 := fun y => if y=x then 1 else 0

def pairMarks {V : Type*} (x y : V) : V → ZMod 2 := pointBit x + pointBit y

def fourMarks {V : Type*} (u v c x : V) : V → ZMod 2 := pairMarks u v + pairMarks c x

def edgeBit {E : Type*} (e : E) : E → ZMod 2 := fun f => if f=e then 1 else 0

namespace HalfGraph

variable {V E : Type*} (g : HalfGraph V E) [Fintype E]

theorem boundary_single {e : E} {x y : V} (h : g.Joins e x y) :
    g.boundary (edgeBit e) = pairMarks x y := by
  funext z
  have here : g.Incident z e ↔ z=x ∨ z=y := by
    rcases h with ⟨l,r⟩|⟨l,r⟩
    · simp [Incident,l,r,eq_comm]
    · simp [Incident,l,r,eq_comm,or_comm]
  unfold boundary
  rw [Finset.sum_eq_single e]
  · have ne := g.joins_ne h
    change (if g.Incident z e then edgeBit e e else 0) = (pointBit x + pointBit y) z
    simp only [edgeBit,ite_true,pointBit,Pi.add_apply,here]
    by_cases zx : z=x
    · have zy : z ≠ y := fun h => ne (zx.symm.trans h)
      rw [ite_eq_left (Or.inl zx),ite_eq_left zx,ite_eq_right zy,add_zero]
    · by_cases zy : z=y
      · rw [ite_eq_left (Or.inr zy),ite_eq_right zx,ite_eq_left zy,zero_add]
      · rw [ite_eq_right (not_or.mpr ⟨zx,zy⟩),ite_eq_right zx,ite_eq_right zy,zero_add]
  · intro j _ hj
    simp [edgeBit,hj]
  · simp

end HalfGraph

/-- A finite route with explicit edge identifiers. Edges may be
repeated; repeated toggles cancel as they should. -/
inductive Route {V E : Type*} (g : HalfGraph V E) : V → V → List E → Prop where
  | nil (x : V) : Route g x x []
  | cons {x y z : V} {e : E} {es : List E} :
      g.Joins e x y → Route g y z es → Route g x z (e::es)

def routeWire {E : Type*} : List E → (E → ZMod 2)
  | [] => 0
  | e::es => edgeBit e + routeWire es

theorem routeWire_zero_of_notMem {E : Type*} {e : E} {es : List E}
    (off : e ∉ es) : routeWire es e=0 := by
  induction es with
  | nil => rfl
  | cons f es ih =>
    have h₁ : e ≠ f := fun eq => off (List.mem_cons.mpr (Or.inl eq))
    have h₂ : e ∉ es := fun mem => off (List.mem_cons.mpr (Or.inr mem))
    simp [routeWire,edgeBit,h₁,ih h₂]

theorem Route.boundary_wire {V E : Type*} {g : HalfGraph V E} [Fintype E]
    {x y : V} {es : List E} (p : Route g x y es) :
    g.boundary (routeWire es) = pairMarks x y := by
  induction p with
  | nil x => rw [routeWire,g.boundary_zero,pairMarks,HalfGraph.bit_fun_add_self]
  | @cons x y z e es edge path ih =>
    rw [routeWire,g.boundary_add,g.boundary_single edge,ih]
    simp only [pairMarks]
    rw [add_assoc,← add_assoc (pointBit y) (pointBit y),HalfGraph.bit_fun_add_self,zero_add]

def LoopFibre {V E : Type*} (g : HalfGraph V E) [Fintype E] (marks : V → ZMod 2) :=
  {σ : E → ZMod 2 // g.boundary σ = marks}

instance {V E : Type*} (g : HalfGraph V E) [Fintype E] (marks : V → ZMod 2) :
    Fintype (LoopFibre g marks) := by
  unfold LoopFibre
  infer_instance

def toggleEquiv {V E : Type*} (g : HalfGraph V E) [Fintype E] {m n : V → ZMod 2}
    (wire : E → ZMod 2) (matchMarks : m+g.boundary wire=n) :
    LoopFibre g m ≃ LoopFibre g n where
  toFun x := ⟨x.val+wire,by rw [g.boundary_add,x.property,matchMarks]⟩
  invFun x := ⟨x.val+wire,by
    rw [g.boundary_add,x.property,← matchMarks,add_assoc,HalfGraph.bit_fun_add_self,add_zero]⟩
  left_inv x := Subtype.ext (by
    change x.val+wire+wire=x.val
    rw [add_assoc,HalfGraph.bit_fun_add_self,add_zero])
  right_inv x := Subtype.ext (by
    change x.val+wire+wire=x.val
    rw [add_assoc,HalfGraph.bit_fun_add_self,add_zero])

def dropMarksEquiv {V E : Type*} {g : HalfGraph V E} [Fintype E]
    {u v c x : V} {es : List E} (p : Route g x c es) :
    LoopFibre g (fourMarks u v c x) ≃ LoopFibre g (pairMarks u v) :=
  toggleEquiv g (routeWire es) (by
    rw [p.boundary_wire,fourMarks,show pairMarks x c = pairMarks c x by unfold pairMarks; exact add_comm _ _,
      add_assoc,HalfGraph.bit_fun_add_self,add_zero])

def moveMarkEquiv {V E : Type*} {g : HalfGraph V E} [Fintype E]
    {u v c x y : V} {es : List E} (p : Route g x y es) :
    LoopFibre g (fourMarks u v c x) ≃ LoopFibre g (fourMarks u v c y) :=
  toggleEquiv g (routeWire es) (by
    rw [p.boundary_wire]
    simp only [fourMarks,pairMarks]
    have eq : pointBit u + pointBit v + (pointBit c + pointBit x) + (pointBit x + pointBit y) =
        (pointBit u + pointBit v + (pointBit c + pointBit y)) + (pointBit x + pointBit x) := by abel
    rw [eq,HalfGraph.bit_fun_add_self,add_zero])

#print axioms HalfGraph.boundary_eq_degree
#print axioms dropMarksEquiv
#print axioms moveMarkEquiv

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.KS

