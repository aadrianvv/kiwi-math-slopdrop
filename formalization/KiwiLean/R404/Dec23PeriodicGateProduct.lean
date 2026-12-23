import KiwiLean.R404.Dec23PeriodicChartLaw
/-! Product cost of any finite number of original open, annular, or
pivotal gates on an injective patch union. No independence is assumed:
it follows from the actual product law on the quotient sites. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PeriodicPlateau
open Set MeasureTheory Pivotal
open scoped ENNReal Classical BigOperators

def masks {ι:Type*}(D:ι→Set Site)(I:Finset ι):Set Site:=⋃i∈I,D i
def tests {ι:Type*}(E:ι→Set Config)(I:Finset ι):Set Config:={w|∀i∈I,w∈E i}

theorem finite_masks {ι:Type*}(D:ι→Set Site)(I:Finset ι)(h:∀i∈I,(D i).Finite):(masks D I).Finite:=
  I.finite_toSet.biUnion h

theorem all_reads {ι:Type*}(D:ι→Set Site)(E:ι→Set Config)(I:Finset ι)(read:∀i∈I,ReadsSites (D i) (E i)):
    ReadsSites (masks D I) (tests E I):=by
  intro a b agree
  have move(i:ι)(hi:i∈I):a∈E i ↔ b∈E i:=read i hi a b (fun x hx=>agree x (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hi,hx⟩⟩))
  exact ⟨fun h i hi=>(move i hi).mp (h i hi),fun h i hi=>(move i hi).mpr (h i hi)⟩

theorem planar_gate_product {ι:Type*}(p:Icc (0:ℝ) 1)(D:ι→Set Site)(E:ι→Set Config)(I:Finset ι)
    (fin:∀i∈I,(D i).Finite)(off:(I:Set ι).PairwiseDisjoint D)(read:∀i∈I,ReadsSites (D i) (E i)):
    (siteLaw p).real (tests E I)=∏i∈I,(siteLaw p).real (E i):=by
  classical
  induction I using Finset.induction_on with
  | empty=>simp [tests]
  | @insert i I hi ih=>
    have hI:I⊆insert i I:=Finset.subset_insert _ _
    have sep:Disjoint (D i) (masks D I):=by
      refine Set.disjoint_left.mpr ?_
      intro z a b
      obtain ⟨j,b⟩:=mem_iUnion.mp b
      obtain ⟨hj,hz⟩:=mem_iUnion.mp b
      exact Set.disjoint_left.mp (off (Finset.mem_insert_self _ _) (hI hj) (fun eq=>hi (eq ▸ hj))) a hz
    have test:tests E (insert i I)=E i∩tests E I:=by ext w;simp [tests]
    rw [test,Finset.prod_insert hi,measureReal_inter_of_reads p (fin _ (Finset.mem_insert_self _ _))
        (finite_masks D I (fun j hj=>fin j (hI hj))) sep (read _ (Finset.mem_insert_self _ _)) (all_reads D E I (fun j hj=>read j (hI hj)))]
    rw [ih (fun j hj=>fin j (hI hj)) (fun _ hj _ hk ne=>off (hI hj) (hI hk) ne) (fun j hj=>read j (hI hj))]

theorem quotient_gate_product {Γ ι:Type*}(π:Site→Γ)(p:Icc (0:ℝ) 1)(D:ι→Set Site)(E:ι→Set Config)(I:Finset ι)
    (fin:∀i∈I,(D i).Finite)(off:(I:Set ι).PairwiseDisjoint D)(read:∀i∈I,ReadsSites (D i) (E i))
    (inj:Set.InjOn π (masks D I)):
    (quotientBits Γ p).real {w|w ∘ π∈tests E I}=∏i∈I,(siteLaw p).real (E i):=
  (chart_probability π (finite_masks D I fin) inj (all_reads D E I read) p).trans (planar_gate_product p D E I fin off read)

#print axioms planar_gate_product
#print axioms quotient_gate_product
end KiwiLean.R404.Triangular.PeriodicPlateau