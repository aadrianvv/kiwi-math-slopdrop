import KiwiLean.R404.TriangularArmTranslation
import KiwiLean.R404.TriangularCylinderHarris

/-! Any genuine local Bernoulli certificate inside the ranked ring is
enough for uniform normalization at an arbitrary finite collection of
separated centers. Only the certificates, not the queried entire ring
and not any gated observation, are asserted independent. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
open Set MeasureTheory Filter
open scoped Classical Topology

theorem translated_certificates_floor (p:Set.Icc (0:ℝ) 1) {L:ℕ}(A:Finset Site)(E T:Set Config)
    (cert:ReadsColors (boxAround 0 L) E)(force:E⊆T)
    (space:∀i∈A,∀j∈A,i≠j→2*L<latticeDist i j):
    ((siteLaw p).real E)^A.card ≤ (siteLaw p).real {u:Config|∀i∈A,shiftConfig i u∈T}:=by
  let D(i:A):Set Site:=boxAround i.val L
  let F(i:A):Set Config:=(shiftConfig i.val) ⁻¹' E
  have P(i:A):ReadsColors (D i) (F i):=by
    intro w v eq
    apply cert (ω:=shiftConfig i.val w) (ω':=shiftConfig i.val v)
    intro x h
    apply eq
    change latticeDist i.val (i.val+x)≤L
    simpa only [add_zero] using (latticeDist_add_left i.val 0 x).trans_le h
  have far:Pairwise fun i j=>Disjoint (D i) (D j):=by
    intro i j no
    apply disjoint_left.mpr
    intro x in1 in2
    have d:=space i.val i.property j.val j.property (fun e=>no (Subtype.ext e))
    have lhs:latticeDist i.val x≤L:=in1
    have rhs:latticeDist j.val x≤L:=in2
    have tri:=latticeDist_triangle i.val x j.val
    rw [latticeDist_comm x j.val] at tri
    omega
  have eq(i:A):(siteLaw p).real (F i)=(siteLaw p).real E:=
    (measurePreserving_shiftConfig p i.val).measureReal_preimage
      (cert.measurableSet (finite_boxAround 0 L)).nullMeasurableSet
  have pr:=siteLaw_iInter_eq_prod_of_disjoint_support p D far (fun i=>finite_boxAround _ _) F P
  simp only [eq,Finset.prod_const,Finset.card_univ,Fintype.card_coe] at pr
  rw [←pr]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro u h i hi
  exact force (mem_iInter.mp h ⟨i,hi⟩)

#print axioms translated_certificates_floor
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
end
