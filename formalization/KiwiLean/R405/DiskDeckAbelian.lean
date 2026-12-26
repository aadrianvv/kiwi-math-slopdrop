import KiwiLean.R405.DeckCentralizer
import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints
import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-! # A recurrent family of genuine disk lifts forces an abelian deck group
Two specified deck maps eventually commute with the same nontrivial lift
close to the identity. Represent the automorphisms on the upper half-plane.
A nontrivial deck matrix is nonelliptic, so its trace cannot vanish. Thus
commuting as *transformations* implies literal matrix commutation. The
commutant of a nonscalar two-by-two matrix is abelian, by a simple three
coordinate determinant calculation. No connected-Lie-group classification.
-/
namespace KiwiLean.R405
open Set Filter Function Topology Matrix
open scoped MatrixGroups UpperHalfPlane
noncomputable section

private def tracelessAxis (A:Matrix (Fin 2) (Fin 2) ℝ) : Fin 3→ℝ :=
  ![A 0 1,A 1 0,A 0 0-A 1 1]

private theorem matrix_commute_axes (A B:Matrix (Fin 2) (Fin 2) ℝ) :
    A*B=B*A ↔ ∀ i j,tracelessAxis A i*tracelessAxis B j=tracelessAxis A j*tracelessAxis B i := by
  constructor
  · intro H i j
    have H₀ := congrFun (congrFun H 0) 0
    have H₁ := congrFun (congrFun H 0) 1
    have H₂ := congrFun (congrFun H 1) 0
    simp only [Matrix.mul_apply,Fin.sum_univ_two] at H₀ H₁ H₂
    fin_cases i <;> fin_cases j <;> simp [tracelessAxis] <;> nlinarith only [H₀,H₁,H₂]
  · intro H
    have H₀:=H 0 1
    have H₁:=H 0 2
    have H₂:=H 1 2
    simp [tracelessAxis] at H₀ H₁ H₂
    ext i j
    fin_cases i <;> fin_cases j
    · change (A*B) 0 0=(B*A) 0 0
      simp only [Matrix.mul_apply,Fin.sum_univ_two];nlinarith only [H₀]
    · change (A*B) 0 1=(B*A) 0 1
      simp only [Matrix.mul_apply,Fin.sum_univ_two];nlinarith only [H₁]
    · change (A*B) 1 0=(B*A) 1 0
      simp only [Matrix.mul_apply,Fin.sum_univ_two];nlinarith only [H₂]
    · change (A*B) 1 1=(B*A) 1 1
      simp only [Matrix.mul_apply,Fin.sum_univ_two];nlinarith only [H₀]

theorem nonscalar_commutant_abelian (A B D:Matrix (Fin 2) (Fin 2) ℝ)
    (hn:A∉Set.range (Matrix.scalar (Fin 2))) (hB:A*B=B*A) (hD:A*D=D*A) : B*D=D*B := by
  have non : ∃ k,tracelessAxis A k≠0 := by
    by_contra! h
    apply hn
    refine ⟨A 0 0,?_⟩
    have h₀:=h 0
    have h₁:=h 1
    have h₂:=h 2
    simp [tracelessAxis] at h₀ h₁ h₂
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply,Matrix.diagonal,h₀,h₁]
    exact sub_eq_zero.mp h₂
  obtain ⟨k,hk⟩:=non
  apply (matrix_commute_axes _ _).mpr
  intro i j
  have b := (matrix_commute_axes _ _).mp hB
  have d := (matrix_commute_axes _ _).mp hD
  apply mul_left_cancel₀ (mul_ne_zero hk hk)
  calc
    _ = (tracelessAxis A k*tracelessAxis B i)*(tracelessAxis A k*tracelessAxis D j) := by ring
    _ = (tracelessAxis A i*tracelessAxis B k)*(tracelessAxis A j*tracelessAxis D k) := by rw [b k i,d k j]
    _ = (tracelessAxis A j*tracelessAxis B k)*(tracelessAxis A i*tracelessAxis D k) := by ring
    _ = (tracelessAxis A k*tracelessAxis B j)*(tracelessAxis A k*tracelessAxis D i) := by rw [b k j,d k i]
    _ = _ := by ring

/-- Scalar ambiguity disappears by taking the trace of the conjugate, not
by unproved continuity of a choice of determinant-one representatives. -/
theorem projective_commute_of_nz_trace (F D:GL (Fin 2) ℝ)
    (hd:D.val.trace≠0) (h:∀z:UpperHalfPlane,F • (D • z)=D • (F • z)) : F*D=D*F := by
  let m := ProjGenLinGroup.mk (n:=Fin 2) (R:=ℝ)
  have he : m (F*D)=m (D*F) := by
    apply eq_of_smul_eq_smul (α:=UpperHalfPlane)
    intro z
    change (F*D) • z=(D*F) • z
    simpa only [mul_smul] using h z
  obtain ⟨u,hu⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp he
  have conj : D*GeneralLinearGroup.scalar (Fin 2) u=F⁻¹*D*F := by
    calc
      _ = F⁻¹*((F*D)*GeneralLinearGroup.scalar (Fin 2) u) := by group
      _ = _ := by rw [hu,mul_assoc]
  have tr := congrArg (fun M:GL (Fin 2) ℝ => M.val.trace) conj
  change Matrix.trace (D.val*(Matrix.scalar (Fin 2) (u:ℝ))) =
    Matrix.trace ((F⁻¹).val*D.val*F.val) at tr
  rw [Matrix.trace_units_conj',Matrix.scalar_apply,←Matrix.smul_eq_mul_diagonal,
    Matrix.trace_smul,smul_eq_mul] at tr
  have u1 : (u:ℝ)=1 := by apply mul_right_cancel₀ hd;rw [tr,one_mul]
  have H : u=1 := Units.ext u1
  simpa only [H,map_one,mul_one] using hu

theorem fixed_point_free_trace {D:GL (Fin 2) ℝ} (pos:0<D.val.det) (free:∀z:UpperHalfPlane,D • z≠z) :
    D.val.trace≠0 := by
  intro hz
  have ell : D.IsElliptic := by
    change D.val.discr<0
    rw [Matrix.discr_fin_two,hz]
    nlinarith
  exact free _ ((UpperHalfPlane.gl_smul_eq_self_iff_eq_fixedPt pos ell).mpr rfl)

theorem upper_half_centralizer_pair (F D E:GL (Fin 2) ℝ) (non:∃z:UpperHalfPlane,F • z≠z)
    (posD:0<D.val.det) (posE:0<E.val.det)
    (freeD:∀z:UpperHalfPlane,D • z≠z) (freeE:∀z:UpperHalfPlane,E • z≠z)
    (htD:∀z:UpperHalfPlane,F • (D • z)=D • (F • z)) (htE:∀z:UpperHalfPlane,F • (E • z)=E • (F • z)) :
    ∀z:UpperHalfPlane,D • (E • z)=E • (D • z) := by
  have hn : F.val∉Set.range (Matrix.scalar (Fin 2)) := by
    obtain ⟨z,hz⟩:=non
    exact fun h => hz (UpperHalfPlane.forall_smul_eq_self_iff_mem_center.mpr
      (GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mpr h) z)
  have HD := projective_commute_of_nz_trace F D (fixed_point_free_trace posD freeD) htD
  have HE := projective_commute_of_nz_trace F E (fixed_point_free_trace posE freeE) htE
  have both : D*E=E*D := Units.ext (nonscalar_commutant_abelian F.val D.val E.val hn
    (congrArg Units.val HD) (congrArg Units.val HE))
  intro z
  rw [←mul_smul,←mul_smul,both]

/-- Every pair in the actual freely acting deck group commutes. The family of
normalized nonscalar lifts is allowed to be completely unrelated to the
choice of matrices for the deck maps. -/
theorem near_identity_mobius_deck_abelian {X:Type*} [TopologicalSpace X]
    (p:UpperHalfPlane→X) (hp:IsCoveringMap p)
    (F:ℕ→GL (Fin 2) ℝ) (f:ℕ→X→X) (hc:∀n,Continuous (fun z:UpperHalfPlane => F n • z))
    (hπ:∀n z,p (F n • z)=f n (p z)) (tend:∀z:UpperHalfPlane,Tendsto (fun n => F n • z) atTop (𝓝 z))
    (nf:∀ᶠ n in atTop,∃z:UpperHalfPlane,F n • z≠z)
    (model:∀D:deck p,∃A:GL (Fin 2) ℝ,0<A.val.det ∧ ∀z:UpperHalfPlane,A • z=(D:UpperHalfPlane≃ₜUpperHalfPlane) z)
    (d e:deck p) :
    ∀z:UpperHalfPlane,(d:UpperHalfPlane≃ₜUpperHalfPlane) ((e:UpperHalfPlane≃ₜUpperHalfPlane) z)=
      (e:UpperHalfPlane≃ₜUpperHalfPlane) ((d:UpperHalfPlane≃ₜUpperHalfPlane) z) := by
  let D : UpperHalfPlane≃ₜUpperHalfPlane := d
  let E : UpperHalfPlane≃ₜUpperHalfPlane := e
  have allFix (T:deck p) (z:UpperHalfPlane) (fix:(T:UpperHalfPlane≃ₜUpperHalfPlane) z=z) :
      ∀w,(T:UpperHalfPlane≃ₜUpperHalfPlane) w=w :=
    congrFun (hp.eq_of_comp_eq (T:UpperHalfPlane≃ₜUpperHalfPlane).continuous continuous_id T.2 z fix)
  by_cases dd:∃z,D z=z
  · obtain ⟨z,hz⟩:=dd
    have H:=allFix d z hz
    intro w;rw [H,H]
  by_cases ee:∃z,E z=z
  · obtain ⟨z,hz⟩:=ee
    have H:=allFix e z hz
    intro w;rw [H,H]
  obtain ⟨A,ad,ha⟩:=model d
  obtain ⟨B,bd,hb⟩:=model e
  have ed := near_identity_lifts_commute_pair hp atTop (fun (n:ℕ) (z:UpperHalfPlane) => F n • z) f hc hπ d e UpperHalfPlane.I tend
  obtain ⟨n,⟨fd,fe⟩,nf⟩:=(ed.and nf).exists
  have hd : ∀z:UpperHalfPlane,A • z≠z := fun z eq => dd ⟨z,(ha z).symm.trans eq⟩
  have he : ∀z:UpperHalfPlane,B • z≠z := fun z eq => ee ⟨z,(hb z).symm.trans eq⟩
  have hAd (z:UpperHalfPlane) : F n • (A • z)=A • (F n • z) := by simpa only [ha] using fd z
  have hBe (z:UpperHalfPlane) : F n • (B • z)=B • (F n • z) := by simpa only [hb] using fe z
  intro z
  simpa only [ha,hb] using upper_half_centralizer_pair (F n) A B nf ad bd hd he hAd hBe z

#print axioms near_identity_mobius_deck_abelian
end
end KiwiLean.R405
