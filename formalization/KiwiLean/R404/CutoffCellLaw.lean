import KiwiLean.R404.CutoffCover
import KiwiLean.R404.Dec23ArmPriceReads

/-! # Exact conditional law of the cells with at least one mark -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff
open Set MeasureTheory Filter GPSMarks GPSLocal ArmMenger GPSQuad Metric Snapshot
open scoped ENNReal NNReal Topology Classical

def records (A : Site → Finset Site) (B : Finset Site) (j : Site) :=
  if j ∈ B then (fires (A j) ∅)ᶜ else fires (A j) ∅

def pattern (A : Site → Finset Site) (L B : Finset Site) : Set Config :=
  {a | ∀ j ∈ L, a ∈ records A B j}

def voidProb (q : Bias) (A : Site → Finset Site) (j : Site) : ℝ := (1-(q:ℝ))^((A j).card)

def productWeight (L B : Finset Site) (v : Site → ℝ) :=
  ∏ j ∈ L, if j ∈ B then 1-v j else v j

theorem records_meas (A : Site → Finset Site) (B : Finset Site) (j : Site) :
    MeasurableSet (records A B j) := by
  unfold records
  split
  · exact (measurable_fires _ _).compl
  exact measurable_fires _ _

theorem pattern_meas (A : Site → Finset Site) (L B : Finset Site) :
    MeasurableSet (pattern A L B) := by
  have eq : pattern A L B = ⋂ j ∈ L, records A B j := by ext;simp [pattern]
  rw [eq]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => records_meas ..

theorem records_reads (A : Site → Finset Site) (B : Finset Site) (j : Site) :
    Pivotal.ReadsSites (A j) (records A B j) := by
  intro a b same
  have eq : (A j).filter (fun i => a i = true) = (A j).filter (fun i => b i = true) :=
    Finset.filter_congr fun i hi => by rw [same i hi]
  unfold records
  split <;> simp only [mem_compl_iff,fires,mem_ofPred,eq]

theorem pattern_reads (A : Site → Finset Site) (L B : Finset Site) :
    Pivotal.ReadsSites (L.biUnion A) (pattern A L B) := by
  intro a b same
  apply forall₂_congr
  intro j hj
  exact records_reads A B j a b (fun i hi => same i (Finset.mem_biUnion.mpr ⟨j,hj,hi⟩))

theorem records_price (q : Bias) (A : Site → Finset Site) (B : Finset Site) (j : Site) :
    (siteLaw q).real (records A B j) = if j ∈ B then 1-voidProb q A j else voidProb q A j := by
  have h : (siteLaw q).real (fires (A j) ∅) = voidProb q A j := by
    simp [fires_price,atom,voidProb]
  by_cases m : j ∈ B
  · rw [records,ite_eq_left m,ite_eq_left m,measureReal_compl (measurable_fires _ _),probReal_univ,h]
  rw [records,ite_eq_right m,ite_eq_right m,h]

theorem pattern_price (q : Bias) (A : Site → Finset Site)
    (dis : Pairwise fun i j => Disjoint (A i) (A j)) (L B : Finset Site) :
    (siteLaw q).real (pattern A L B) = productWeight L B (voidProb q A) := by
  induction L using Finset.induction_on with
  | empty => simp [pattern,productWeight]
  | @insert j L hj ih =>
    have eq : pattern A (insert j L) B = records A B j ∩ pattern A L B := by
      ext; simp [pattern]
    have off : Disjoint (A j : Set Site) (L.biUnion A) := by
      apply disjoint_left.mpr
      intro i hi hi'
      obtain ⟨k,hk,h⟩ := Finset.mem_biUnion.mp hi'
      exact Finset.disjoint_left.mp (dis (show j ≠ k by rintro rfl;contradiction)) hi h
    rw [eq,Pivotal.measureReal_inter_of_reads q (Finset.finite_toSet _) (Finset.finite_toSet _)
      off (records_reads A B j) (pattern_reads A L B),ih,records_price]
    simp only [productWeight,Finset.prod_insert hj]

#print axioms pattern_price
end KiwiLean.R404.Triangular.GPSPlane.Cutoff
