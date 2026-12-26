import KiwiLean.R405.DiskDeckAbelian
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
import Mathlib.Tactic

/-! # One common real boundary point and a cyclic real period
A fixed-point-free Möbius map A of positive determinant has a real
eigenline. Every matrix commuting with A fixes that very line: in the
finite chart this follows by evaluating the lower row of the commutator on a
real root of the fixed-point quadratic. The argument includes the parabolic
double root. After conjugating to infinity, all elements are affine.
For the resulting translations or dilations a genuine local sheet of the
covering isolates the identity in the one-parameter group. Its full real
period group is exactly one cyclic subgroup, possibly the trivial group.
-/
namespace KiwiLean.R405
open Set Filter Function Metric Topology Matrix
open scoped MatrixGroups UpperHalfPlane
noncomputable section

/-- A projectively commuting family preserves a single real boundary point.
The disjunct on the left means infinity; the second formulates a homogeneous
eigenline equation and never divides by a potentially vanishing denominator. -/
theorem common_real_boundary_of_free {ι:Type*} (A:GL (Fin 2) ℝ) (D:ι→GL (Fin 2) ℝ)
    (pos:0<A.val.det) (free:∀z:UpperHalfPlane,A • z≠z)
    (comm:∀i (z:UpperHalfPlane),D i • (A • z)=A • (D i • z)) :
    (∀ i,(D i) 1 0=0) ∨ ∃r:ℝ,∀i,(D i) 0 0*r+(D i) 0 1 = r*((D i) 1 0*r+(D i) 1 1) := by
  have H (i:ι) : A.val*(D i).val = (D i).val*A.val :=
    congrArg Units.val (projective_commute_of_nz_trace (D i) A (fixed_point_free_trace pos free) (comm i)).symm
  have h00 (i:ι) := congrFun (congrFun (H i) 0) 0
  have h10 (i:ι) := congrFun (congrFun (H i) 1) 0
  simp only [Matrix.mul_apply,Fin.sum_univ_two] at h00 h10
  by_cases hc:A 1 0=0
  · left
    by_cases hb:A 0 1=0
    · have hdiff : A 0 0≠A 1 1 := by
        intro h
        apply free UpperHalfPlane.I
        apply (UpperHalfPlane.gl_smul_eq_self_iff_quadratic pos).mpr
        simp [hc,hb,h]
      intro i
      have hh := h10 i
      change A 1 0*(D i) 0 0 + A 1 1*(D i) 1 0 =
        (D i) 1 0*A 0 0+(D i) 1 1*A 1 0 at hh
      have prod : (A 0 0-A 1 1)*(D i) 1 0=0 := by rw [hc] at hh;nlinarith only [hh]
      exact (mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr hdiff)
    · intro i
      have hh := h00 i
      change A 0 0*(D i) 0 0 + A 0 1*(D i) 1 0 =
        (D i) 0 0*A 0 0+(D i) 0 1*A 1 0 at hh
      have prod : A 0 1*(D i) 1 0=0 := by rw [hc] at hh;nlinarith only [hh]
      exact (mul_eq_zero.mp prod).resolve_left hb
  · right
    have nd : 0≤A.val.discr := le_of_not_gt fun h => free _ ((UpperHalfPlane.gl_smul_eq_self_iff_eq_fixedPt pos h).mpr rfl)
    have eqd : discrim (A 1 0) (A 1 1-A 0 0) (-A 0 1) = A.val.discr := by
      simp only [discrim,Matrix.discr_fin_two,Matrix.trace_fin_two,Matrix.det_fin_two]
      ring
    obtain ⟨r,rr⟩:=exists_quadratic_eq_zero hc ⟨Real.sqrt A.val.discr,eqd.trans (Real.mul_self_sqrt nd).symm⟩
    refine ⟨r,fun i => ?_⟩
    apply mul_left_cancel₀ hc
    have H₀:=h00 i
    have H₁:=h10 i
    change A 0 0*(D i) 0 0 + A 0 1*(D i) 1 0 =
      (D i) 0 0*A 0 0+(D i) 0 1*A 1 0 at H₀
    change A 1 0*(D i) 0 0 + A 1 1*(D i) 1 0 =
      (D i) 1 0*A 0 0+(D i) 1 1*A 1 0 at H₁
    linear_combination r*H₁ - H₀ - (D i) 1 0*rr

/-- All commuting real-affine maps are translations, or all are scalings
around the same finite real boundary point. -/
theorem affine_family_common_center {ι:Type*} (a b:ι→ℝ)
    (comm:∀i j,a i*b j+b i=a j*b i+b j) :
    (∀i,a i=1) ∨ ∃x:ℝ,∀i,b i=(1-a i)*x := by
  by_cases h:∀i,a i=1
  · exact Or.inl h
  · push Not at h
    obtain ⟨k,hk⟩:=h
    right
    refine ⟨b k/(1-a k),fun i => ?_⟩
    field_simp [sub_ne_zero.mpr hk.symm]
    linear_combination -comm k i

/-- Stabilizer periods of the *whole projected orbit*, not a selected or
hypothetical abstract group, represented by one real generator. -/
theorem covering_flow_periods_cyclic {E X:Type*} [TopologicalSpace E] [TopologicalSpace X]
    (p:E→X) (hp:IsCoveringMap p) (L:ℝ→E→E) (h0:∀z,L 0 z=z)
    (ha:∀s t z,L (s+t) z=L s (L t z)) (o:E) (hc:ContinuousAt (fun s => L s o) 0)
    (free:∀t,L t o=o → t=0) :
    ∃ T:ℝ,∀t,(∀z,p (L t z)=p z) ↔ ∃ k:ℤ,(k:ℝ)*T=t := by
  let H : AddSubgroup ℝ := {
    carrier := {t|∀z,p (L t z)=p z}
    zero_mem' := fun z => by rw [h0]
    add_mem' := fun hs ht z => by rw [ha,hs,ht]
    neg_mem' := fun {s} hs z => by calc
      p (L (-s) z) = p (L s (L (-s) z)) := (hs _).symm
      _ = p z := by rw [←ha,add_neg_cancel,h0] }
  obtain ⟨e,he,eq⟩:=hp.isLocalHomeomorph o
  have hit : ∀ᶠ s in 𝓝 (0:ℝ),L s o∈e.source := hc.eventually (e.open_source.mem_nhds (by simpa only [h0] using he))
  obtain ⟨δ,hδ,ballδ⟩:=Metric.mem_nhds_iff.mp hit
  have sep : Disjoint (H:Set ℝ) (Ioo 0 δ) := by
    refine Set.disjoint_left.mpr fun t ht hh => ?_
    have ht' : L t o∈e.source := ballδ (by simpa [Real.dist_eq,abs_of_pos hh.1] using hh.2)
    have same := e.injOn ht' he (show e (L t o)=e o by simpa only [←eq] using ht o)
    exact hh.1.ne' (free t same)
  obtain ⟨T,hT⟩:=H.isAddCyclic_iff_exists_zmultiples_eq_top.mp (AddSubgroup.isAddCyclic_of_disjoint_Ioo_zero hδ sep)
  refine ⟨T,fun t => ?_⟩
  change t∈H ↔ _
  rw [←hT,AddSubgroup.mem_zmultiples_iff]
  simp only [zsmul_eq_mul]

#print axioms common_real_boundary_of_free
#print axioms covering_flow_periods_cyclic
end
end KiwiLean.R405
