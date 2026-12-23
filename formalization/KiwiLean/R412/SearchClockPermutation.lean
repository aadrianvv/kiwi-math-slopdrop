import KiwiLean.R412.GlobalSmallBall
import KiwiLean.R412.ClockMass

/-! Bellman minima and *all* tested path inequalities are unchanged by
renumbering LP columns. The cost-preserving transport is on genuine labelled
walks; neither a preferred Bellman minimizer nor an LP optimizer need commute
with permutations. -/
set_option autoImplicit false
open Finset
noncomputable section
namespace KiwiLean.R412.Adaptive
variable {X : Type*} {m n N : ℕ} {d : Coordinates X m} {f : Coordinates X n}
  {y : Point m} {z : Point n}

structure Coordinates.SameReads (d : Coordinates X m) (y : Point m) (f : Coordinates X n)
    (z : Point n) : Prop where
  base : ∀ h a b,y (d.base h a b)=z (f.base h a b)
  extra : ∀ h i c a b,y (d.extra h i c a b)=z (f.extra h i c a b)

namespace Coordinates.SameReads
variable (H : d.SameReads y f z)
include H

theorem symm : f.SameReads z d y :=
  ⟨fun h a b => (H.base h a b).symm,fun h i c a b => (H.extra h i c a b).symm⟩

theorem pathData {xs : List X} (P : PathData d xs N y) : PathData f xs N z := by
  refine ⟨P.complete,⟨?_,?_⟩,?_,?_⟩
  · intro h hh a b; rw [←H.base];exact P.positive.1 h hh a b
  · intro h hh i hi c a b;rw [←H.extra];exact P.positive.2 h hh i hi c a b
  · intro h hh a b;rw [←H.base,←H.base];exact P.symmetric_base h hh a b
  · intro h hh i hi c a b;rw [←H.extra,←H.extra];exact P.symmetric_extra h hh i hi c a b

/-- Transfer a legal walk preserving every edge's rational cost. -/
theorem walk (c : ℕ→X) (h : ℕ) {S : Finset X} {a b : X} {p : List (Fin m)}
    (W : LabelWalk (PathData.edges d c h) S a b p) :
    ∃q,LabelWalk (PathData.edges f c h) S a b q ∧ cost z q=cost y p := by
  induction W with
  | nil a => exact ⟨[],.nil a,rfl⟩
  | @cons a v b i p ha hi _ ih =>
    obtain ⟨q,hq,eq⟩:=ih
    rcases List.mem_cons.mp hi with rfl|hi
    · exact ⟨_,.cons ha (List.mem_cons_self ..) hq,congrArg₂ (·+·) (H.base h a v).symm eq⟩
    · obtain ⟨k,hk,rfl⟩:=List.mem_map.mp hi
      exact ⟨_,.cons ha (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨k,hk,rfl⟩)) hq,
        congrArg₂ (·+·) (H.extra h k (c k) a v).symm eq⟩

variable [Fintype X] [DecidableEq X]

theorem path_eq {xs ys : List X} (P : PathData d xs N y) (Q : PathData f ys N z)
    (c : ℕ→X) (h : ℕ) : P.path c h=Q.path c h := by
  let k := min h N
  let hk : k≤N := min_le_right ..
  let A := P.network c k hk
  let B := Q.network c k hk
  have ds (u v : X) : A.length u v=B.length u v := by
    obtain ⟨l,hl,e⟩:=H.walk c k (A.legal u v)
    obtain ⟨r,hr,t⟩:=H.symm.walk c k (B.legal u v)
    exact le_antisymm ((A.minimal hr).trans_eq t) ((B.minimal hl).trans_eq e)
  apply PseudoMetricSpace.ext
  exact congrArg Dist.mk (funext fun u => funext fun v => congrArg Rat.cast (ds u v))

omit [DecidableEq X] in
theorem passes (q : Probe X N) (P : d.passes q y) : f.passes q z := by
  intro r hr
  have E (i:ℕ) : ∃p, i≤q.level.val → LabelWalk (d.links q i) univ q.start (q.centres i) p ∧ cost y p=cost z (r i) := by
    by_cases h : i≤q.level.val
    · obtain ⟨p,hp,e⟩:=H.symm.walk q.centres i (hr i h)
      exact ⟨p,fun _ => ⟨hp,e⟩⟩
    · exact ⟨[],fun t=>False.elim (h t)⟩
  choose p hp using E
  have u := P p (fun i hi => (hp i hi).1)
  change z (f.base q.level q.start (q.centres q.level)) ≤ _
  rw [←H.base]
  rw [bundle_cost] at u ⊢
  obtain e : (∑ i∈range (q.level.val+1),cost y (p i))=(∑ i∈range (q.level.val+1),cost z (r i)) :=
    sum_congr rfl fun i hi => (hp i (Nat.le_of_lt_succ (mem_range.mp hi))).2
  exact u.trans_eq (congrArg (·+(1/8:ℚ)) e)
end Coordinates.SameReads
end KiwiLean.R412.Adaptive

namespace KiwiLean.R412.Bump.Clock
open Adaptive
variable {X I : Type*} {M N m n : ℕ} (C : Clock X I M N m) (d : Coordinates X n) (y : Point n)
  (H : C.coor.SameReads C.values d y)

def readdress : Clock X I M N n :=
  ⟨y,d,C.vertices,H.pathData C.data,C.labels,C.K,C.b,C.s,C.profile,C.blocked⟩

@[simp] theorem readdress_base (h : ℕ) : (C.readdress d y H).base h=C.base h :=
  funext fun x => funext fun z => congrArg Rat.cast (H.base h x z).symm
@[simp] theorem readdress_extra (h i : ℕ) (c : X) : (C.readdress d y H).extra h i c=C.extra h i c :=
  funext fun x => funext fun z => congrArg Rat.cast (H.extra h i c x z).symm

theorem readdress_input (P : C.Input) : (C.readdress d y H).Input := by
  refine ⟨P.hm,P.count,P.hb,P.hb',P.hk,P.hs,P.radix_eq,?_,?_,?_⟩
  · intro h hh;rw [readdress_base];exact P.base_pay h hh
  · intro h hh i hi c;rw [readdress_extra];exact P.extra_pay h hh i hi c
  · intro h hh a ha b hb;rw [readdress_base] at hb;exact P.suppression h hh a ha b hb

variable [Fintype X]
theorem readdress_volume {z : I→X} (V : C.Volume z) : (C.readdress d y H).Volume z := by
  refine ⟨V.anchor,V.start,V.stop,V.point,?_,?_⟩
  · intro h hh a b;rw [readdress_base];exact V.capped h hh a b
  · intro h hh a;rw [readdress_base];exact V.local_mass h hh a

variable [DecidableEq X] (W : History X M)
theorem readdress_level (h : ℕ) : (C.readdress d y H).level W h=C.level W h := by
  have paths := funext fun t : Cell X M => (H.path_eq C.data (H.pathData C.data) (W.tower.centres h t W.tower.fallback) h).symm
  unfold level
  congr 1

theorem readdress_delta (h : ℕ) : (C.readdress d y H).delta W h=C.delta W h := by
  unfold delta;rw [readdress_level];rfl

theorem readdress_complete (P : C.Complete W) : (C.readdress d y H).Complete W := by
  have Hd := funext (C.readdress_delta d y H W)
  exact ⟨Hd.symm ▸ P.carriers,fun h hh => (P.next h hh).trans (C.readdress_delta d y H W h).symm,
    fun h hh => (C.readdress_level d y H W h).symm ▸ P.valid h hh⟩

omit [DecidableEq X] in
theorem readdress_passing (P : C.Passing W) : (C.readdress d y H).Passing W :=
  fun q hq => H.passes q (P q hq)

#print axioms readdress_complete
#print axioms readdress_passing
end KiwiLean.R412.Bump.Clock
