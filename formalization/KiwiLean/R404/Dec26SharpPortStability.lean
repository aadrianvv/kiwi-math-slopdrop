import KiwiLean.R404.Dec25CorridorRectangleFaces
import KiwiLean.R404.RingWiredExterior
import KiwiLean.R398.ArmDomain

/-! Simultaneous one-terminal perturbations on one actual triangular
site configuration.  All boards, all fixed banks, and the Boolean program
are allowed to vary across the finite family.  No separation between
observations, independence, or stochastic coupling is postulated. -/
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.SingleMove
open Set MeasureTheory RimRead KiwiLean.R398.Arm
open scoped Classical
noncomputable section

def linkRead (D P Q:Rect)(b:Bool)(u:Config) : Prop :=
  across (D.sites∩{z|u z=b}) P.sites Q.sites

def charge (D P Q:Rect)(r:ℕ) : Set Config :=
  {u|∃b:Bool,¬(across (D.sites∩{z|u z=b}) (P.grow r).sites (Q.grow r).sites ↔ linkRead D P Q b u)}

theorem exact_disagreement {D P P' Q:Rect} {r:ℕ}
    (a:P.sites⊆(P'.grow r).sites)(b:P'.sites⊆(P.grow r).sites) {u:Config}
    (h:u∉charge D P Q r ∪ charge D P' Q r) :
    ∀ c:Bool, linkRead D P Q c u ↔ linkRead D P' Q c u := by
  intro c
  have one (B T:Rect) (sub:B.sites⊆(T.grow r).sites) (out:u∉charge D T Q r)
      (yes:linkRead D B Q c u): linkRead D T Q c u := by
    have eq:across (D.sites∩{z|u z=c}) (T.grow r).sites (Q.grow r).sites ↔
        linkRead D T Q c u := not_not.mp (fun bad => out ⟨c,bad⟩)
    obtain ⟨x,hx,y,hy,w⟩:=yes
    exact eq.mp ⟨x,sub hx,y,Q.self_grow r hy,w⟩
  exact ⟨one _ _ a (fun x=>h (Or.inr x)),one _ _ b (fun x=>h (Or.inl x))⟩

theorem program_disagreement {ι:Type*} [Fintype ι] (D P P' Q : ι→Rect) (r:ι→ℕ)
    (a:∀i,(P i).sites⊆((P' i).grow (r i)).sites)
    (b:∀i,(P' i).sites⊆((P i).grow (r i)).sites)
    (program:(ι→Bool→Prop)→Prop) :
    {u:Config|¬(program (fun i c=>linkRead (D i) (P i) (Q i) c u) ↔
                   program (fun i c=>linkRead (D i) (P' i) (Q i) c u))} ⊆
       ⋃ i,charge (D i) (P i) (Q i) (r i) ∪ charge (D i) (P' i) (Q i) (r i) := by
  intro u hu
  by_contra miss
  have same i c := (exact_disagreement (a i) (b i)
    (fun h => miss (mem_iUnion.mpr ⟨i,h⟩))) c
  exact hu (Iff.of_eq (congrArg program (funext fun i=>funext fun c=>propext (same i c))))

theorem program_error_price {ι:Type*} [Fintype ι] (D P P' Q : ι→Rect) (r:ι→ℕ)
    (a:∀i,(P i).sites⊆((P' i).grow (r i)).sites)
    (b:∀i,(P' i).sites⊆((P i).grow (r i)).sites)
    (program:(ι→Bool→Prop)→Prop) {fees:ι→ℝ}
    (h:∀i,(siteLaw critical).real (charge (D i) (P i) (Q i) (r i))+
       (siteLaw critical).real (charge (D i) (P' i) (Q i) (r i))≤fees i) :
    (siteLaw critical).real {u:Config|¬(program (fun i c=>linkRead (D i) (P i) (Q i) c u) ↔
                    program (fun i c=>linkRead (D i) (P' i) (Q i) c u))} ≤ ∑ i,fees i := by
  apply (measureReal_mono (program_disagreement D P P' Q r a b program)).trans
  apply (measureReal_iUnion_fintype_le _).trans
  exact Finset.sum_le_sum (fun i _ => (measureReal_union_le ..).trans (h i))

#print axioms exact_disagreement
#print axioms program_error_price
end
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.SingleMove
