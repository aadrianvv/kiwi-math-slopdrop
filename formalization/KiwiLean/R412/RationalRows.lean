import KiwiLean.R412.SheetSize
import Mathlib.Data.List.NodupEquivFin

section
/-!
# R412: the executable sparse LP assembler

No geometric object, choice of witness, real comparison or quotient
to list operation occurs in this compiler. The gates are finite
flags, support sets and labelled graph tables. Terms that occur
twice on one side of a row remain two list entries. The objective
and adaptive cuts are dealt with by the separate oracle.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 1536
open Finset

namespace KiwiLean.R412.Adaptive

/-- Only the truth values of five local tests, and finite labels,
vertices and lengths of routes, are needed to build every row. -/
structure RawMatrix (X I L E : Type*) (n : E → ℕ) where
  graph : X → X → Bool
  ordered : E → X → X → Bool
  paired : E → X → X → Bool
  tied : E → X → X → Bool
  route : X → X → Option L → Bool
  parts : X → X → Option L → Parts X E
  site : ∀ e, Fin (n e+1) → X
  support : E → Finset X
  labels : List I
  points : I → Finset X
  z : I → X
  den : ℕ
  scale : ℕ → ℚ
  K : ℚ

namespace RawMatrix
open Tests

variable {X I B L E : Type*} {n : E → ℕ} {N m : ℕ}

abbrev Columns (X I : Type*) (n : E → ℕ) (N : ℕ) :=
  PackIndex X I N ⊕ Fin (N+1) × (Σ e, RulerIndex X I (n e))

abbrev Rows (X I L : Type*) (n : E → ℕ) (N m : ℕ) :=
  Blocks I X N m ⊕ Fin (N+1) × ((Σ e, RulerRows X I (n e)) ⊕ (X × X × Option L))

variable (T : RawMatrix X I L E n)

/-- Retain the supplied order of the finite labels. -/
def active [DecidableEq X] [DecidableEq I] (P : I → Finset X) (t : I × X × X) :=
  decide (t.1 ∈ T.labels ∧ t.2.1 ∈ P t.1 ∧ t.2.2 ∈ P t.1)

def edgeRows (g : X → X → Bool) (f : X → X → Fin m) (s : ℚ) : Tests (X × X) m :=
  fun p => guard (g p.1 p.2 = true) ⟨[f p.1 p.2],[],1/s⟩

def measures (f : X → X → Fin m) (B : ℚ) : Tests X m :=
  fun x => ⟨[],T.labels.map (fun i => f x (T.z i)),T.den*B-T.labels.length⟩

def diameter [DecidableEq X] [DecidableEq I] (f : X → X → Fin m) (u : I → Fin m)
    (a : ℚ) : Tests (GaugeRows I X) m :=
  merge (between u 0 1)
    (merge (fun t => guard (T.active T.points t = true)
      ⟨[f t.2.1 t.2.2],[u t.1],0⟩)
      (fun _ => ⟨T.labels.map u,[],T.den*a⟩))

variable (d : Coordinates X m) (u : GaugeSlots X I N m)

def current [DecidableEq X] [DecidableEq I] (j : Fin (N+1)) : Tests (LevelRows I X) m :=
  merge (metric (d.base j)) (merge (edgeRows T.graph (d.base j) (T.scale j))
    (merge (T.measures (d.base j) (10*T.K*T.scale j))
      (T.diameter (d.base j) (u j none) (4*T.K*T.scale 0/T.scale j))))

def earlier [DecidableEq X] [DecidableEq I] (p : Fin (N+1) × Fin (N+1) × X) :
    Tests (EarlierRows I X) m :=
  let f := d.extra p.1 p.2.1 p.2.2
  protect (p.2.1 < p.1)
    (merge (metric f) (merge (dominates (d.base p.1) f)
      (T.diameter f (u p.1 (some p.2)) (4*T.K*T.scale p.2.1/T.scale p.1))))

def baseRows [DecidableEq X] [DecidableEq I] : Tests (Blocks I X N m) m :=
  merge (box m) (merge (each (T.current d u)) (each (T.earlier d u)))

variable (e : E) (f : X → X → Fin m)

def orderRows (s : ℚ) : Tests (OrderIndex X) m :=
  merge (metric f) (merge (edgeRows (T.paired e) f s)
    (merge (fun t => guard (T.tied e t.1 t.2 = true) ⟨[f t.1 t.2],[],0⟩)
      (merge (fun t => guard (T.ordered e t.1 t.2.1 = true ∧ T.ordered e t.2.1 t.2.2 = true)
        ⟨[f t.1 t.2.1],[f t.1 t.2.2],0⟩)
        (fun t => guard (T.ordered e t.1 t.2.1 = true ∧ T.ordered e t.2.1 t.2.2 = true)
          ⟨[f t.2.1 t.2.2],[f t.1 t.2.2],0⟩))))

def scalarRows (a : X) (v : X → Fin m) (s : ℚ) : Tests (ScalarIndex X) m :=
  merge (fun x => ⟨[v x],[f a x],0⟩)
    (merge (fun x => ⟨[],[v x,f a x],0⟩)
      (merge (fun x => guard (T.ordered e x a = true) ⟨[v x,f a x],[],0⟩)
        (merge (fun x => guard (T.ordered e a x = true) ⟨[f a x],[v x],0⟩)
          (merge (fun p => ⟨[v p.1],[v p.2,f p.1 p.2,f p.1 p.2],0⟩)
            (merge (fun p => guard (T.ordered e p.1 p.2 = true) ⟨[v p.1],[v p.2],0⟩)
              (fun p => guard (T.paired e p.1 p.2 = true) ⟨[v p.1],[v p.2],1/s⟩))))))

def swing [DecidableEq X] [DecidableEq I] (v : X → Fin m) (a : I → Fin m) :
    Tests (GaugeRows I X) m :=
  merge (between a 0 2)
    (merge (fun t => guard (T.active (fun i => T.points i ∩ T.support e) t = true)
      ⟨[v t.2.1],[v t.2.2,a t.1],0⟩)
      (fun _ => ⟨T.labels.map a,[],T.den*(2*T.K)⟩))

def rulerRows [DecidableEq X] [DecidableEq I] (A : RulerIndex X I (n e) → Fin m)
    (s : ℚ) : Tests (RulerRows X I (n e)) m :=
  merge (T.orderRows e (Ruler.dis A) s) (each (fun j =>
    merge (T.scalarRows e (Ruler.dis A) (T.site e j) (Ruler.val A j) s)
      (T.swing e (Ruler.val A j) (Ruler.osc A j))))

def visit (g : E → X → X → Fin m) (P : Parts X E) :=
  (List.finRange P.n).map (fun i => g (P.edge i) (P.src i) (P.dst i))

def linkRows (g : E → X → X → Fin m) : Tests (X × X × Option L) m :=
  fun p => guard (T.route p.1 p.2.1 p.2.2 = true)
    ⟨[f p.1 p.2.1],visit g (T.parts p.1 p.2.1 p.2.2),0⟩

variable (J : Columns X I n N ↪ Fin m)

def first : PackIndex X I N ↪ Fin m :=
  ⟨fun i => J (.inl i),fun _ _ h => Sum.inl.inj (J.injective h)⟩

def axes (j : Fin (N+1)) (e : E) (i : RulerIndex X I (n e)) :=
  J (.inr (j,⟨e,i⟩))

def tests [DecidableEq X] [DecidableEq I] : Tests (Rows X I L n N m) m :=
  let c := Pack.coor (first J)
  (T.baseRows c (Pack.slots (first J))).merge (each fun j =>
    Tests.merge (fun p : Σ e, RulerRows X I (n e) =>
      T.rulerRows p.1 (axes J j p.1) (T.scale j) p.2)
        (T.linkRows (c.base j) (fun e => Ruler.dis (axes J j e))))

def compile [DecidableEq X] [DecidableEq I] : System (Rows X I L n N m) m :=
  (T.tests J).matrix

end RawMatrix
end KiwiLean.R412.Adaptive
end

section
/-!
# R412: actual ordered row and column names

An enumeration is a list, not a `Trunc` or a set with a chosen
ordering. Products, sums and dependent sums preserve it by finite
list operations. Canonically ordered source vertices suffice; the
few other ground alphabets are the fixed host and its dictionary.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 8192
open Finset
namespace KiwiLean.R412.Adaptive

class Printed (α : Type*) where
  names : List α
  unique : names.Nodup
  full : ∀ a, a ∈ names

namespace Printed

variable {α β : Type*}

def list (α : Type*) [Printed α] : List α := names

theorem mem [Printed α] (a : α) : a ∈ list α := full a

theorem nodup (α : Type*) [Printed α] : (list α).Nodup := unique

@[instance_reducible] def cover [DecidableEq α] (l : List α) (h : ∀ a, a ∈ l) : Printed α :=
  ⟨l.dedup,List.nodup_dedup _,fun a => List.mem_dedup.mpr (h a)⟩

instance : Printed Unit := ⟨[()],by simp,by simp⟩

instance (n : ℕ) : Printed (Fin n) :=
  ⟨List.finRange n,List.nodup_finRange _,by simp⟩

instance [Printed α] : Printed (Option α) :=
  ⟨none :: (list α).map some,
    List.nodup_cons.mpr ⟨by simp,(nodup α).map (fun _ _ h => Option.some.inj h)⟩,by
    rintro (_|a)
    · exact .head _
    · exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨a,mem a,rfl⟩))⟩

@[instance_reducible] def sumOrder (A : Printed α) (B : Printed β) : Printed (α ⊕ β) := by
  letI : Printed α := A
  letI : Printed β := B
  refine ⟨(list α).map Sum.inl ++ (list β).map Sum.inr,?_,?_⟩
  · refine List.nodup_append.mpr ⟨(nodup α).map (fun _ _ h => Sum.inl.inj h),
      (nodup β).map (fun _ _ h => Sum.inr.inj h),?_⟩
    intro x hx y hy
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    exact fun h => nomatch h
  rintro (a|b)
  · exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨a,mem a,rfl⟩))
  · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨b,mem b,rfl⟩))

@[instance_reducible] def pairOrder (A : Printed α) (B : Printed β) : Printed (α × β) := by
  letI : Printed α := A
  letI : Printed β := B
  exact ⟨list α ×ˢ list β,(nodup α).product (nodup β),
    fun ⟨a,b⟩ => List.mem_product.mpr ⟨mem a,mem b⟩⟩

@[instance_reducible] def sigmaOrder {γ : α → Type*} (A : Printed α)
    (B : ∀ a, Printed (γ a)) : Printed (Σ a, γ a) := by
  letI : Printed α := A
  letI : ∀ a, Printed (γ a) := B
  exact ⟨(list α).sigma fun a => list (γ a),(nodup α).sigma (fun a => nodup (γ a)),
    fun ⟨a,b⟩ => List.mem_sigma.mpr ⟨mem a,mem b⟩⟩

instance [a : Printed α] [b : Printed β] : Printed (α ⊕ β) := sumOrder a b

instance [a : Printed α] [b : Printed β] : Printed (α × β) := pairOrder a b

instance {γ : α → Type*} [a : Printed α] [b : ∀ i, Printed (γ i)] :
    Printed (Σ i, γ i) := sigmaOrder a b

variable [Printed α] [DecidableEq α]

def select (s : Finset α) := (list α).filter fun a => a ∈ s

theorem select_perm (s : Finset α) : (select s).Perm s.toList := by
  refine (List.perm_ext_iff_of_nodup ((nodup α).filter _) (nodup_toList _)).mpr ?_
  simp [mem]

variable [Fintype α]

theorem length (α : Type*) [Printed α] [Fintype α] :
    (list α).length = Fintype.card α := by
  classical
  have hp : (list α).Perm univ.toList :=
    (List.perm_ext_iff_of_nodup (nodup α) (nodup_toList _)).mpr (by simp [mem])
  simpa using hp.length_eq

def numbering {n : ℕ} (h : Fintype.card α = n) : α ≃ Fin n :=
  ((nodup α).getEquivOfForallMemList _ mem).symm.trans (finCongr ((length α).trans h))

end Printed

namespace RawMatrix

variable (X I : Type*) {E : Type*} (n : E → ℕ) (N : ℕ)
    [Printed X] [Printed I] [Printed E]

@[instance_reducible] private def outerOrder (m : ℕ) : Printed (Tests.Blocks I X N m) :=
  inferInstance

@[instance_reducible] private def siteOrder (a : ℕ) : Printed (RulerRows X I a) :=
  inferInstance

@[instance_reducible] private def allOrder (L : Type*) [Printed L] (m : ℕ) :
    Printed (Rows X I L n N m) :=
  Printed.sumOrder (outerOrder X I N m) (Printed.pairOrder inferInstance
    (Printed.sumOrder (Printed.sigmaOrder (inferInstance : Printed E) (fun e => siteOrder X I (n e)))
      (inferInstance : Printed (X × X × Option L))))

def orderedRows (L : Type*) [Printed L] (m : ℕ) : List (Rows X I L n N m) :=
  @Printed.names _ (allOrder X I n N L m)

theorem covers (L : Type*) [Printed L] (m : ℕ) :
    ∀ i, i ∈ orderedRows X I n N L m := @Printed.full _ (allOrder X I n N L m)

theorem no_repetition (L : Type*) [Printed L] (m : ℕ) :
    (orderedRows X I n N L m).Nodup := @Printed.unique _ (allOrder X I n N L m)

variable [Fintype X] [Fintype I] [Fintype E]

variable [DecidableEq X] [DecidableEq I] [DecidableEq E]

def number {m : ℕ} (h : Fintype.card (Columns X I n N) = m) : Columns X I n N ≃ Fin m :=
  Printed.numbering h

variable {X I} {B L : Type*} {N}

def indexing (S : Sheet X I B L E N) : S.Columns ≃ Fin S.size :=
  number X I S.steps N S.columns_card

omit [DecidableEq X] [DecidableEq I] [DecidableEq E] in
theorem rowCount [Printed L] [Fintype L] (S : Sheet X I B L E N) (m : ℕ) :
    (orderedRows X I S.steps N L m).length = S.height m :=
  letI := allOrder X I S.steps N L m
  (Printed.length (Rows X I L S.steps N m)).trans S.rows_card

#print axioms covers
#print axioms no_repetition
#print axioms rowCount
end RawMatrix
end KiwiLean.R412.Adaptive
end

section
/-!
# R412: the compiler assembles exactly the mathematical LP

The order of the finite labels and the order used to visit a route
do not affect coefficient multiplicities. Equality below is of the
actual rational matrix and right hand side for every column injection,
not merely an implication between two feasibility predicates.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 600000
open Finset
open scoped Classical

namespace KiwiLean.R412.Adaptive.RawMatrix
open Tests

private structure SameRow {m : ℕ} (a b : SparseRow m) : Prop where
  left : a.left.Perm b.left
  right : a.right.Perm b.right
  rhs : a.rhs = b.rhs

private def Agree {ι : Type*} {m : ℕ} (A B : Tests ι m) := ∀ i, SameRow (A i) (B i)

variable {m : ℕ} {ι κ : Type*}

private theorem identical {A : Tests ι m} : Agree A A :=
  fun _ => ⟨List.Perm.refl _,List.Perm.refl _,rfl⟩

private theorem combine {A A' : Tests ι m} {B B' : Tests κ m}
    (a : Agree A A') (b : Agree B B') : Agree (A.merge B) (A'.merge B')
  | .inl i => a i
  | .inr i => b i

private theorem vary {A A' : ι → Tests κ m} (a : ∀ i, Agree (A i) (A' i)) :
    Agree (each A) (each A') := fun p => a p.1 p.2

private theorem guarded {p q : Prop} {dp : Decidable p} {dq : Decidable q} {a b : SparseRow m}
    (h : p ↔ q) (e : SameRow a b) : SameRow (@Tests.guard m p dp a) (@Tests.guard m q dq b) := by
  by_cases hp : p
  · simpa only [Tests.guard,ite_eq_left hp,ite_eq_left (h.mp hp)] using e
  · rw [Tests.guard,Tests.guard,ite_eq_right hp,ite_eq_right (mt h.mpr hp)]
    exact ⟨List.Perm.refl _,List.Perm.refl _,rfl⟩

private theorem same_gate {p q : Prop} {dp : Decidable p} {dq : Decidable q} {a : SparseRow m}
    (h : p ↔ q) : SameRow (@Tests.guard m p dp a) (@Tests.guard m q dq a) :=
  guarded h ⟨List.Perm.refl _,List.Perm.refl _,rfl⟩

private theorem same_edges {X : Type*} {g : X → X → Bool} {G : SimpleGraph X}
    (h : ∀ x y, g x y = true ↔ G.Adj x y) (f : X → X → Fin m) (s : ℚ) :
    Agree (edgeRows g f s) (edges G f s) := fun _ => same_gate (h _ _)

private theorem eq_of_agree {A B : Tests ι m} (h : Agree A B) : A.matrix = B.matrix := by
  unfold Tests.matrix
  congr 1
  · funext i j
    rw [SparseRow.coeff,SparseRow.coeff,(h i).left.count_eq,(h i).right.count_eq]
  · funext i
    exact (h i).rhs

variable {X I B L E : Type*} {N : ℕ} {S : Sheet X I B L E N}
  {T : RawMatrix X I L E S.steps}

structure Represents (T : RawMatrix X I L E S.steps) : Prop where
  graph : ∀ x y, T.graph x y = true ↔ S.graph.Adj x y
  ordered : ∀ e x y, T.ordered e x y = true ↔ (S.ruler e).before x y
  paired : ∀ e x y, T.paired e x y = true ↔ (S.ruler e).paired.Adj x y
  tied : ∀ e x y, T.tied e x y = true ↔ (S.ruler e).tied x y
  route : ∀ x y p, T.route x y p = true ↔ S.atlas.path x y (localRoute p)
  parts : ∀ x y p, T.parts x y p = S.parts x y (localRoute p)
  site : ∀ e, T.site e = (S.ruler e).site
  support : T.support = S.support
  labels : T.labels.Perm S.labels.labels.toList
  points : T.points = S.labels.points
  z : T.z = S.z
  den : T.den = S.den
  scale : T.scale = S.scale
  K : T.K = S.K

namespace Represents

variable (h : Represents (S := S) T)
include h

private theorem same_measures (f : X → X → Fin m) (a : ℚ) :
    Agree (T.measures f a) (Tests.measures S.labels f S.z S.den a) := by
  intro x
  rw [RawMatrix.measures,Tests.measures,h.den,h.z,h.labels.length_eq,Finset.length_toList]
  exact ⟨List.Perm.refl _,h.labels.map _,rfl⟩

variable [DecidableEq X] [DecidableEq I]

private theorem same_diam (f : X → X → Fin m) (u : I → Fin m) (a : ℚ) :
    Agree (T.diameter f u a) (diam S.labels f u S.den a) := by
  rw [diameter,diam,h.den]
  refine combine identical (combine (fun t => same_gate ?_) (fun _ =>
    ⟨h.labels.map _,List.Perm.refl _,rfl⟩))
  simp only [active,decide_eq_true_eq,h.labels.mem_iff,Finset.mem_toList,h.points]

private theorem base (d : Coordinates X m) (u : GaugeSlots X I N m) :
    Agree (T.baseRows d u) (blocks S.graph S.labels S.z d u S.scale S.K S.den) := by
  rw [baseRows,blocks]
  refine combine identical (combine (vary ?_) (vary ?_))
  · intro j
    rw [RawMatrix.current,Tests.current,h.scale,h.K]
    exact combine identical (combine (same_edges h.graph _ _)
      (combine (h.same_measures _ _) (h.same_diam _ _ _)))
  · intro p
    simp only [RawMatrix.earlier,Tests.earlier,h.scale,h.K]
    have ha := combine (identical (A := metric (d.extra p.1 p.2.1 p.2.2)))
      (combine (identical (A := dominates (d.base p.1) (d.extra p.1 p.2.1 p.2.2)))
        (h.same_diam (d.extra p.1 p.2.1 p.2.2) (u p.1 (some p.2))
          (4*S.K*S.scale p.2.1/S.scale p.1)))
    exact fun i => guarded Iff.rfl (ha i)

omit [DecidableEq X] [DecidableEq I] in
private theorem order (e : E) (f : X → X → Fin m) (s : ℚ) :
    Agree (T.orderRows e f s) (orderMatrix (S.ruler e) f s) := by
  rw [orderRows,orderMatrix]
  refine combine identical (combine (same_edges (h.paired e) _ _)
    (combine (fun _ => same_gate (h.tied e _ _)) (combine ?_ ?_)))
  all_goals exact fun _ => same_gate (and_congr (h.ordered e _ _) (h.ordered e _ _))

omit [DecidableEq X] [DecidableEq I] in
private theorem scalar (e : E) (f : X → X → Fin m) (a : X) (v : X → Fin m) (s : ℚ) :
    Agree (T.scalarRows e f a v s) (scalarMatrix (S.ruler e) f a v s) := by
  rw [scalarRows,scalarMatrix]
  exact combine identical (combine identical
    (combine (fun _ => same_gate (h.ordered e _ _))
      (combine (fun _ => same_gate (h.ordered e _ _)) (combine identical
        (combine (fun _ => same_gate (h.ordered e _ _)) (fun _ => same_gate (h.paired e _ _)))))))

private theorem scatter (e : E) (v : X → Fin m) (a : I → Fin m) :
    Agree (T.swing e v a)
      (swingMatrix (S.labels.onSupport (S.support e)) v a S.den S.K) := by
  rw [swing,swingMatrix,h.den,h.K]
  refine combine identical (combine (fun _ => same_gate ?_) (fun _ =>
    ⟨h.labels.map _,List.Perm.refl _,rfl⟩))
  simp only [active,decide_eq_true_eq,h.labels.mem_iff,Finset.mem_toList,h.points,h.support,
    Threshold.Family.onSupport,mem_inter]

private theorem axis (e : E) (A : RulerIndex X I (S.steps e) → Fin m) (s : ℚ) :
    Agree (T.rulerRows e A s)
      ((S.ruler e).equations A (S.labels.onSupport (S.support e)) S.den s S.K) := by
  rw [RawMatrix.rulerRows,Ruler.equations,h.site]
  exact combine (h.order _ _ _) (vary fun _ => combine (h.scalar _ _ _ _ _) (h.scatter _ _ _))

omit [DecidableEq X] [DecidableEq I] in
private theorem link (f : X → X → Fin m) (g : E → X → X → Fin m) :
    Agree (T.linkRows f g) (links S.atlas S.parts f g) := by
  rintro ⟨x,y,p⟩
  simp only [linkRows,links,h.parts]
  refine guarded (h.route x y p) ⟨List.Perm.refl _,?_,rfl⟩
  let k := (S.parts x y (localRoute p)).n
  have hp : (List.finRange k).Perm (univ.toList : List (Fin k)) :=
    (List.perm_ext_iff_of_nodup (List.nodup_finRange _) (nodup_toList _)).mpr (by simp)
  exact hp.map _

theorem compile_eq (J : S.Columns ↪ Fin m) : T.compile J = S.matrix J := by
  apply eq_of_agree
  rw [tests,Sheet.tests]
  refine combine (h.base (S.coor J) (Pack.slots (S.base J))) (vary ?_)
  intro j
  refine combine ?_ (h.link _ _)
  rintro ⟨e,i⟩
  simp only [Sheet.atLevel,h.scale]
  exact h.axis e (S.axes J j e) (S.scale j) i

end Represents

#print axioms Represents.compile_eq
end KiwiLean.R412.Adaptive.RawMatrix
end
