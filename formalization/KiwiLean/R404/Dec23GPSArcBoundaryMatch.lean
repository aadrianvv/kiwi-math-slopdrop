import KiwiLean.R404.Dec23GPSArcNearest
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Separation.Hausdorff

/-! No boundary reparametrization assumption is hidden in the reduction to
the classical Jordan--Schönflies theorem. Two simple arcs joining the
same endpoints and otherwise disjoint have a boundary homeomorphism
sending the *given* parameter of the first arc to (t,0). Its extension
is exactly the ambient theorem's ordinary boundary-extension input. -/
noncomputable section
open Real Set Function Filter TopologicalSpace Topology
namespace KiwiLean.R404.GPSArc
variable {X Y T : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
variable [TopologicalSpace T] [CompactSpace T]

theorem matched_ranges (f : C(T,X)) (g : C(T,Y))
    (same : ∀u v : T, f u=f v ↔ g u=g v) :
    ∃ h : Set.range f ≃ₜ Set.range g, ∀u : T, (h ⟨f u,mem_range_self u⟩).val=g u := by
  let F (u : T) : Set.range f := ⟨f u,mem_range_self u⟩
  let G (u : T) : Set.range g := ⟨g u,mem_range_self u⟩
  have cf : Continuous F := f.continuous.subtype_mk _
  have cg : Continuous G := g.continuous.subtype_mk _
  have sf : Surjective F := by rintro ⟨_,u,rfl⟩;exact ⟨u,rfl⟩
  have sg : Surjective G := by rintro ⟨_,u,rfl⟩;exact ⟨u,rfl⟩
  let h (x : Set.range f) := G (sf x).choose
  let k (y : Set.range g) := F (sg y).choose
  have hF (u) : h (F u)=G u :=
    Subtype.ext ((same _ _).mp (congrArg Subtype.val (sf (F u)).choose_spec))
  have kG (u) : k (G u)=F u :=
    Subtype.ext ((same _ _).mpr (congrArg Subtype.val (sg (G u)).choose_spec))
  have ch : Continuous h := cf.isClosedMap.isQuotientMap cf sf |>.continuous_iff.mpr (by
    have e : h ∘ F=G := funext hF;rw [e];exact cg)
  have ck : Continuous k := cg.isClosedMap.isQuotientMap cg sg |>.continuous_iff.mpr (by
    have e : k ∘ G=F := funext kG;rw [e];exact cf)
  refine ⟨⟨⟨h,k,(fun x => ?_),(fun y => ?_)⟩,ch,ck⟩,fun u => congrArg Subtype.val (hF u)⟩
  · obtain ⟨u,rfl⟩:=sf x;rw [hF,kG]
  · obtain ⟨u,rfl⟩:=sg y;rw [kG,hF]

structure ReturnArc {X : Type*} [TopologicalSpace X] (g : C(unitInterval,X)) where
  arc : C(unitInterval,X)
  injective : Injective arc
  left : g 0=arc 0
  right : g 1=arc 1
  separate : ∀ s t : unitInterval,g s=arc t → s=0 ∧ t=0 ∨ s=1 ∧ t=1

def doubleArc {X : Type*} [TopologicalSpace X] (f g : C(unitInterval,X)) : C(unitInterval ⊕ unitInterval,X) :=
  ⟨Sum.elim f g,continuous_sum_dom.mpr ⟨f.continuous,g.continuous⟩⟩
def baseline : C(unitInterval,ℝ×ℝ) := ⟨fun t => (t.val,0),continuous_subtype_val.prodMk continuous_const⟩
def arch : C(unitInterval,ℝ×ℝ) := ⟨fun t => (t.val,t.val*(1-t.val)),by fun_prop⟩
def modelReturn : ReturnArc baseline where
  arc := arch
  injective := fun _ _ e => Subtype.ext (congrArg Prod.fst e)
  left := by ext <;> norm_num [baseline,arch]
  right := by ext <;> norm_num [baseline,arch]
  separate s t e := by
    have v : s=t := Subtype.ext (congrArg Prod.fst e)
    have h : t.val*(1-t.val)=0 := (congrArg Prod.snd e).symm
    rw [v]
    rcases mul_eq_zero.mp h with z|o
    · exact Or.inl ⟨Subtype.ext z,Subtype.ext z⟩
    · have h1 : t=1 := Subtype.ext (by change t.val=1;linarith only [o])
      exact Or.inr ⟨h1,h1⟩

theorem boundary_match (f : C(unitInterval,X)) (fi : Injective f) (g : ReturnArc f) :
    ∃h : Set.range (doubleArc f g.arc) ≃ₜ Set.range (doubleArc baseline arch),
      ∀t : unitInterval,(h ⟨f t,mem_range_self (Sum.inl t)⟩).val=(t.val,0) := by
  have left : Injective baseline := fun _ _ e => Subtype.ext (congrArg Prod.fst e)
  have cross (s t : unitInterval) : f s=g.arc t ↔ baseline s=arch t := by
    constructor
    · intro e
      rcases g.separate _ _ e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact modelReturn.left
      · exact modelReturn.right
    · intro e
      rcases modelReturn.separate _ _ e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact g.left
      · exact g.right
  have pairs : ∀u v,doubleArc f g.arc u=doubleArc f g.arc v ↔
      doubleArc baseline arch u=doubleArc baseline arch v := by
    rintro (s|s) (t|t)
    · exact fi.eq_iff.trans left.eq_iff.symm
    · exact cross s t
    · exact eq_comm.trans ((cross t s).trans eq_comm)
    · exact g.injective.eq_iff.trans modelReturn.injective.eq_iff.symm
  obtain ⟨h,hh⟩:=matched_ranges (doubleArc f g.arc) (doubleArc baseline arch) pairs
  exact ⟨h,fun t => hh (Sum.inl t)⟩

#print axioms matched_ranges
#print axioms boundary_match
end KiwiLean.R404.GPSArc
