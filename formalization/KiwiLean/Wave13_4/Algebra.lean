import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.Unramified.Field

/-! Algebraicity and unique formal matrix solutions of proper quadratic systems. -/

open Set

namespace KiwiLean.Wave13_4

set_option maxHeartbeats 2000000 in
/-- It suffices to kill a field's generators for every scalar-valued
derivation: the dual of the module of Kähler differentials separates points. -/
theorem algebraic_of_killing_generators {K L ι : Type*}
    [Field K] [Field L] [Algebra K L] [Finite ι] (y : ι → L)
    (hy : ∀ D : Derivation K (IntermediateField.adjoin K (range y))
        (IntermediateField.adjoin K (range y)), ∀ i,
      D ⟨y i,IntermediateField.subset_adjoin _ _ (mem_range_self i)⟩ = 0) :
    ∀ i, IsAlgebraic K (y i) := by
  let L' := IntermediateField.adjoin K (range y)
  let d := KaehlerDifferential.D K L'
  have allD (D : Derivation K L' L') (u : L') : D u = 0 := by
    obtain ⟨x,hx⟩ := u
    apply IntermediateField.adjoin_induction (F := K) (s := range y)
      (motive := fun v h => D (⟨v,h⟩ : L') = 0) ?_ ?_ ?_ ?_ ?_ hx
    · intro v hv
      obtain ⟨i,rfl⟩ := hv
      exact hy D i
    · intro a
      exact D.map_algebraMap a
    · intro a b ha hb ia ib
      change D ((⟨a,ha⟩ : L') + ⟨b,hb⟩) = 0
      rw [map_add,ia,ib,add_zero]
    · intro a ha ia
      change D ((⟨a,ha⟩ : L')⁻¹) = 0
      rw [D.leibniz_inv,ia,smul_zero]
    · intro a b ha hb ia ib
      change D ((⟨a,ha⟩ : L') * ⟨b,hb⟩) = 0
      rw [D.leibniz,ia,ib,smul_zero,smul_zero,add_zero]
  have hd (u : L') : d u = 0 := by
    apply Module.eval_apply_injective L'
    apply LinearMap.ext
    intro f
    change f (d u) = f 0
    rw [map_zero]
    exact allD (KaehlerDifferential.linearMapEquivDerivation K L' f) u
  have H := KaehlerDifferential.span_range_derivation K L'
  have hs : range d ⊆ {0} := by
    rintro _ ⟨u,rfl⟩
    exact hd u
  have hbot : Submodule.span L' (range d) = ⊥ :=
    le_antisymm (by simpa using Submodule.span_mono (R := L') hs) bot_le
  have hzero (x : Ω[L'⁄K]) : x = 0 := by
    have hm : x ∈ Submodule.span L' (range d) := by rw [H]; trivial
    rwa [hbot,Submodule.mem_bot] at hm
  let : Algebra.FormallyUnramified K L' := ⟨⟨fun x z => (hzero x).trans (hzero z).symm⟩⟩
  let : Finite (range y) := Set.finite_range y |>.to_subtype
  let : Algebra.IsSeparable K L' := Algebra.FormallyUnramified.isSeparable K L'
  intro i
  exact (Algebra.IsAlgebraic.isAlgebraic (R := K) (⟨y i,IntermediateField.subset_adjoin _ _
    (mem_range_self i)⟩ : L')).algHom L'.val

end KiwiLean.Wave13_4

open scoped BigOperators
open Finset Matrix

namespace KiwiLean.Wave13_4

variable {ι R : Type*} [Fintype ι] [CommRing R]

/-- Linearization of the homogeneous quadratic vector function with
coefficient array c at y. -/
def quadraticLinearization (c : ι → ι → ι → R) (y : ι → R) : Matrix ι ι R :=
  fun i j => (∑ k, c i j k * y k) + ∑ k, c i k j * y k

theorem quadraticLinearization_apply (c : ι → ι → ι → R) (y z : ι → R) (i : ι) :
    (quadraticLinearization c y *ᵥ z) i =
      ∑ j, ∑ k, c i j k * (y j * z k + y k * z j) := by
  classical
  unfold Matrix.mulVec dotProduct quadraticLinearization
  simp only [add_mul,Finset.sum_add_distrib,Finset.sum_mul,mul_add]
  rw [add_comm]
  congr 1
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring
  · apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring

section Derivative

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [DecidableEq ι]

theorem derivation_zero_of_quadratic_system (a : ι → K) (c : ι → ι → ι → K)
    (t : K) (y : ι → L)
    (eqs : ∀ i, y i = algebraMap K L (a i) + algebraMap K L t *
      ∑ j, ∑ k, algebraMap K L (c i j k) * y j * y k)
    (hdet : (1 - algebraMap K L t • quadraticLinearization
      (fun i j k => algebraMap K L (c i j k)) y).det ≠ 0)
    (D : Derivation K L L) : ∀ i, D (y i) = 0 := by
  classical
  let z i := D (y i)
  let c' i j k := algebraMap K L (c i j k)
  let m := quadraticLinearization c' y
  let A : Matrix ι ι L := 1 - algebraMap K L t • m
  have H (i : ι) : z i = algebraMap K L t *
      ∑ j, ∑ k, c' i j k * (y j * z k + y k * z j) := by
    have h := congrArg D (eqs i)
    simp only [map_add, D.map_algebraMap, zero_add, D.leibniz,
      smul_eq_mul, mul_zero, add_zero, map_sum] at h
    change z i = _ at h ⊢
    rw [h]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    change _ = algebraMap K L (c i j k) * _
    ring
  have hAz : A *ᵥ z = A *ᵥ 0 := by
    funext i
    rw [Matrix.mulVec_zero]
    dsimp only [A]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    change z i - algebraMap K L t * (m *ᵥ z) i = 0
    rw [sub_eq_zero,quadraticLinearization_apply]
    exact H i
  have hz : z = 0 := Matrix.mulVec_injective_of_det_ne_zero hdet hAz
  exact congrFun hz

end Derivative

end KiwiLean.Wave13_4

open Set Finset Matrix
namespace KiwiLean.Wave13_4

set_option maxHeartbeats 1500000 in
/-- Each component of a solution of a quadratic system over a field is
algebraic if its linearization as a fixed-point system has invertible
Jacobian. This exact criterion is used for the excursion series. -/
theorem algebraic_of_quadratic_system {K L ι : Type*}
    [Field K] [Field L] [Algebra K L] [Fintype ι] [DecidableEq ι]
    (a : ι → K) (c : ι → ι → ι → K) (t : K) (y : ι → L)
    (eqs : ∀ i, y i = algebraMap K L (a i) + algebraMap K L t *
      ∑ j, ∑ k, algebraMap K L (c i j k) * y j * y k)
    (hdet : (1 - algebraMap K L t • quadraticLinearization
      (fun i j k => algebraMap K L (c i j k)) y).det ≠ 0) :
    ∀ i, IsAlgebraic K (y i) := by
  apply algebraic_of_killing_generators y
  let L' := IntermediateField.adjoin K (range y)
  let yy (i : ι) : L' := ⟨y i,IntermediateField.subset_adjoin _ _ (mem_range_self i)⟩
  have hy (k : ι) : L'.val (yy k) = y k := rfl
  have he (i : ι) : yy i = algebraMap K L' (a i) + algebraMap K L' t *
      ∑ j, ∑ k, algebraMap K L' (c i j k) * yy j * yy k := by
    apply Subtype.ext
    change L'.val (yy i) = L'.val (algebraMap K L' (a i) + algebraMap K L' t *
      ∑ j, ∑ k, algebraMap K L' (c i j k) * yy j * yy k)
    simpa only [hy, map_add, map_mul, map_sum,
      AlgHom.commutes] using eqs i
  let J : Matrix ι ι L' := 1 - algebraMap K L' t • quadraticLinearization
      (fun i j k => algebraMap K L' (c i j k)) yy
  have hm : J.map L'.val = 1 - algebraMap K L t • quadraticLinearization
      (fun i j k => algebraMap K L (c i j k)) y := by
    ext i j
    rw [Matrix.map_apply]
    simp only [J, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_sub, map_mul,
      quadraticLinearization, map_add, map_sum, AlgHom.commutes]
    have hone : L'.val ((1 : Matrix ι ι L') i j) = (1 : Matrix ι ι L) i j := by
      by_cases h : i = j <;> simp [Matrix.one_apply,h]
    simp only [hone,hy]
  have hd : J.det ≠ 0 := by
    intro hz
    apply hdet
    rw [← hm]
    change (L'.val.mapMatrix J).det = 0
    rw [← L'.val.map_det,hz,map_zero]
  intro D i
  exact derivation_zero_of_quadratic_system a c t yy he hd D i

end KiwiLean.Wave13_4

open scoped LaurentSeries PowerSeries RatFunc
open Matrix
namespace KiwiLean.Wave13_4

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]

theorem map_quad_jacobian {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (c : ι → ι → ι → R) (y : ι → R) (t : R) :
    f.mapMatrix (1 - t • quadraticLinearization c y) =
      1 - f t • quadraticLinearization (fun i j k => f (c i j k)) (fun i => f (y i)) := by
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    map_sub, map_mul, quadraticLinearization, map_add, map_sum]
  have h : f ((1 : Matrix ι ι R) i j) = (1 : Matrix ι ι S) i j := by
    by_cases h : i = j <;> simp [Matrix.one_apply,h]
  rw [h]

theorem quad_jacobian_det_nonzero (c : ι → ι → ι → F⟦X⟧) (y : ι → F⟦X⟧) :
    (1 - (PowerSeries.X : F⟦X⟧) • quadraticLinearization c y).det ≠ 0 := by
  intro hz
  have h := (PowerSeries.constantCoeff (R:=F)).map_det (1 -
    (PowerSeries.X : F⟦X⟧) • quadraticLinearization c y)
  rw [map_quad_jacobian,PowerSeries.constantCoeff_X,zero_smul,sub_zero,Matrix.det_one,
    hz,map_zero] at h
  exact zero_ne_one h

theorem ratfuncConstant_eq_series (a : F) :
    algebraMap (RatFunc F) F⸨X⸩ (RatFunc.C a) =
      algebraMap F⟦X⟧ F⸨X⸩ (PowerSeries.C a) := by
  rw [← RatFunc.algebraMap_C, ← Polynomial.coe_C]
  exact (RatFunc.coe_coe (Polynomial.C a)).symm

theorem ratfuncX_eq_series :
    algebraMap (RatFunc F) F⸨X⸩ RatFunc.X =
      algebraMap F⟦X⟧ F⸨X⸩ PowerSeries.X := by
  rw [← RatFunc.algebraMap_X, ← Polynomial.coe_X]
  exact (RatFunc.coe_coe (Polynomial.X : Polynomial F)).symm

set_option maxHeartbeats 1500000 in
/-- Each component is algebraic over F(X) once the exact finite quadratic
system holds as a formal power series. The Jacobian has constant part I. -/
theorem powerSeries_algebraic_of_quadratic_system (a : ι → F) (c : ι → ι → ι → F)
    (y : ι → F⟦X⟧)
    (eqs : ∀ i, y i = PowerSeries.C (a i) + PowerSeries.X *
      ∑ j, ∑ k, PowerSeries.C (c i j k) * y j * y k) :
    ∀ i, IsAlgebraic (RatFunc F) (algebraMap F⟦X⟧ F⸨X⸩ (y i)) := by
  let f := algebraMap F⟦X⟧ F⸨X⸩
  let J := 1 - (PowerSeries.X : F⟦X⟧) • quadraticLinearization
    (fun i j k => PowerSeries.C (c i j k)) y
  have hJ : J.det ≠ 0 := quad_jacobian_det_nonzero _ _
  apply algebraic_of_quadratic_system (fun i => RatFunc.C (a i))
    (fun i j k => RatFunc.C (c i j k)) RatFunc.X (fun i => f (y i))
  · intro i
    simpa only [map_add,map_mul,map_sum,ratfuncConstant_eq_series,ratfuncX_eq_series,f]
      using congrArg f (eqs i)
  · rw [ratfuncX_eq_series]
    simp_rw [ratfuncConstant_eq_series]
    have hm := f.map_det J
    rw [show f.mapMatrix J = _ from map_quad_jacobian f _ _ _] at hm
    rw [← hm]
    exact (map_ne_zero_iff f (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := F))).2 hJ

end KiwiLean.Wave13_4

open scoped PowerSeries RatFunc LaurentSeries
open Matrix
namespace KiwiLean.Wave13_4

variable {F σ : Type*} [Field F] [Fintype σ] [DecidableEq σ]

abbrev MatrixSlot (σ : Type*) := (σ × σ) ⊕ (σ × σ)

def slotEval {R : Type*} (A B : Matrix σ σ R) : MatrixSlot σ → R
  | .inl (i,j) => A i j
  | .inr (i,j) => B i j

def eQuadratic (U D : Matrix σ σ F) (i j : σ) : MatrixSlot σ → MatrixSlot σ → F
  | .inl (a,b), .inl (c,d) => if d = j then U i a * D b c else 0
  | _, _ => 0

def pQuadratic (U : Matrix σ σ F) (i j : σ) : MatrixSlot σ → MatrixSlot σ → F
  | .inl (a,b), .inr (c,d) => if a = i ∧ d = j then U b c else 0
  | _, _ => 0

theorem eQuadratic_apply (U D : Matrix σ σ F) (E P : Matrix σ σ F⟦X⟧) (i j : σ) :
    (∑ u, ∑ v, PowerSeries.C (eQuadratic U D i j u v) *
      slotEval E P u * slotEval E P v) =
      (PowerSeries.C.mapMatrix U * E * PowerSeries.C.mapMatrix D * E) i j := by
  classical
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,eQuadratic,slotEval,
    map_zero,zero_mul,Finset.sum_const_zero,add_zero]
  simp only [apply_ite PowerSeries.C,map_zero,ite_mul,zero_mul,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,map_mul]
  simp only [mul_assoc]
  simp only [Matrix.mul_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  ring

theorem pQuadratic_apply (U : Matrix σ σ F) (E P : Matrix σ σ F⟦X⟧) (i j : σ) :
    (∑ u, ∑ v, PowerSeries.C (pQuadratic U i j u v) *
      slotEval E P u * slotEval E P v) =
      (E * PowerSeries.C.mapMatrix U * P) i j := by
  classical
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,pQuadratic,slotEval,
    map_zero,zero_mul,Finset.sum_const_zero,add_zero,zero_add]
  simp only [apply_ite PowerSeries.C,map_zero,ite_mul,zero_mul,ite_and,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.sum_ite_irrel,Finset.sum_const_zero]
  simp only [mul_assoc]
  simp only [Matrix.mul_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

set_option maxHeartbeats 1500000 in
/-- The two transfer matrices are jointly algebraic; substituting the
excursion equation into the prefix equation makes both systems quadratic
and puts every nonconstant term behind one factor of X. -/
theorem transfer_series_algebraic
    (U D : Matrix σ σ F) (E P : Matrix σ σ F⟦X⟧)
    (hE : E = 1 + (PowerSeries.X : F⟦X⟧) • (PowerSeries.C.mapMatrix U * E *
      PowerSeries.C.mapMatrix D * E))
    (hP : P = E + (PowerSeries.X : F⟦X⟧) • (E * PowerSeries.C.mapMatrix U * P)) :
    ∀ x : MatrixSlot σ, IsAlgebraic (RatFunc F) (algebraMap F⟦X⟧ F⸨X⸩ (slotEval E P x)) := by
  classical
  let c (x : MatrixSlot σ) u v := match x with
    | .inl (i,j) => eQuadratic U D i j u v
    | .inr (i,j) => eQuadratic U D i j u v + pQuadratic U i j u v
  apply powerSeries_algebraic_of_quadratic_system (slotEval (1 : Matrix σ σ F) 1) c
  rintro (⟨i,j⟩ | ⟨i,j⟩)
  · change E i j = _ + _ * (∑ u, ∑ v,
      PowerSeries.C (eQuadratic U D i j u v) * slotEval E P u * slotEval E P v)
    rw [eQuadratic_apply]
    have h := congrFun (congrFun hE i) j
    simpa [slotEval,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul] using h
  · change P i j = _ + _ * (∑ u, ∑ v,
      PowerSeries.C (eQuadratic U D i j u v + pQuadratic U i j u v) *
        slotEval E P u * slotEval E P v)
    simp only [map_add,add_mul,Finset.sum_add_distrib]
    rw [eQuadratic_apply,pQuadratic_apply]
    have h₁ := congrFun (congrFun hP i) j
    have h₂ := congrFun (congrFun hE i) j
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] at h₁ h₂
    rw [h₂] at h₁
    simpa [slotEval, Matrix.one_apply,mul_add,add_assoc] using h₁

end KiwiLean.Wave13_4

open scoped PowerSeries RatFunc LaurentSeries
open Finset
namespace KiwiLean.Wave13_4

variable {R ι : Type*} [CommRing R] [Fintype ι]

theorem coeff_quadratic_succ (a : R) (c : ι → ι → R) (y : ι → R⟦X⟧) (n : ℕ) :
    PowerSeries.coeff (n+1)
      (PowerSeries.C a + PowerSeries.X * ∑ j, ∑ k, PowerSeries.C (c j k) * y j * y k) =
        ∑ j, ∑ k, c j k * ∑ p ∈ antidiagonal n,
          PowerSeries.coeff p.1 (y j) * PowerSeries.coeff p.2 (y k) := by
  rw [map_add,PowerSeries.coeff_succ_C,PowerSeries.coeff_succ_X_mul,zero_add]
  simp only [map_sum,mul_assoc,PowerSeries.coeff_C_mul]
  simp only [PowerSeries.coeff_mul]

theorem quadratic_series_unique (a : ι → R) (c : ι → ι → ι → R)
    (y z : ι → R⟦X⟧)
    (hy : ∀ i, y i = PowerSeries.C (a i) + PowerSeries.X *
      ∑ j, ∑ k, PowerSeries.C (c i j k) * y j * y k)
    (hz : ∀ i, z i = PowerSeries.C (a i) + PowerSeries.X *
      ∑ j, ∑ k, PowerSeries.C (c i j k) * z j * z k) : y = z := by
  suffices H : ∀ n i, PowerSeries.coeff n (y i) = PowerSeries.coeff n (z i) by
    funext i
    exact PowerSeries.ext (fun n => H n i)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro i
    have H₁ := congrArg (PowerSeries.coeff n) (hy i)
    have H₂ := congrArg (PowerSeries.coeff n) (hz i)
    rw [H₁,H₂]
    cases n with
    | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff]
    | succ n =>
      rw [coeff_quadratic_succ,coeff_quadratic_succ]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      congr 1
      refine Finset.sum_congr rfl fun p hp => ?_
      have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      rw [ih p.1 (by omega) j, ih p.2 (by omega) k]

variable {F : Type*} [Field F] [DecidableEq ι]

/-- Summing the prefix series over accepting states preserves algebraicity. -/
theorem accepted_transfer_series_algebraic
    (U D : Matrix ι ι F) (E P : Matrix ι ι F⟦X⟧)
    (hE : E = 1 + (PowerSeries.X : F⟦X⟧) • (PowerSeries.C.mapMatrix U * E *
      PowerSeries.C.mapMatrix D * E))
    (hP : P = E + (PowerSeries.X : F⟦X⟧) • (E * PowerSeries.C.mapMatrix U * P))
    (start : ι) (accepted : Finset ι) :
    IsAlgebraic (RatFunc F) (algebraMap F⟦X⟧ F⸨X⸩ (∑ j ∈ accepted, P start j)) := by
  rw [map_sum,isAlgebraic_iff_isIntegral]
  apply IsIntegral.sum
  intro j _
  rw [← isAlgebraic_iff_isIntegral]
  exact transfer_series_algebraic U D E P hE hP (.inr (start,j))

end KiwiLean.Wave13_4

open scoped PowerSeries RatFunc LaurentSeries
open Finset
namespace KiwiLean.Wave13_4

variable {R ι : Type*} [CommRing R] [Fintype ι]

/-- Coefficients computed in increasing degree. In the successor case every
factor uses a smaller index, certified by membership in the antidiagonal. -/
noncomputable def quadraticCoeff (a : ι → R) (c : ι → ι → ι → R) (n : ℕ) (i : ι) : R :=
  match n with
  | 0 => a i
  | n+1 => ∑ j, ∑ k, c i j k * ∑ p ∈ (antidiagonal n).attach,
      quadraticCoeff a c p.val.1 j * quadraticCoeff a c p.val.2 k
termination_by n
decreasing_by
  all_goals
    have H := Finset.HasAntidiagonal.mem_antidiagonal.mp p.property
    omega

noncomputable def quadraticSeries (a : ι → R) (c : ι → ι → ι → R) (i : ι) : R⟦X⟧ :=
  PowerSeries.mk (fun n => quadraticCoeff a c n i)

theorem quadraticSeries_spec (a : ι → R) (c : ι → ι → ι → R) (i : ι) :
    quadraticSeries a c i = PowerSeries.C (a i) + PowerSeries.X *
      ∑ j, ∑ k, PowerSeries.C (c i j k) * quadraticSeries a c j * quadraticSeries a c k := by
  ext n
  cases n with
  | zero =>
    simp [quadraticSeries, quadraticCoeff, PowerSeries.coeff_zero_eq_constantCoeff]
  | succ n =>
    rw [coeff_quadratic_succ]
    simp only [quadraticSeries,PowerSeries.coeff_mk]
    rw [quadraticCoeff]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    congr 1
    exact Finset.sum_attach (antidiagonal n) (fun p =>
      quadraticCoeff a c p.1 j * quadraticCoeff a c p.2 k)

end KiwiLean.Wave13_4

open scoped PowerSeries RatFunc LaurentSeries
open Matrix
namespace KiwiLean.Wave13_4

variable {F σ : Type*} [Field F] [Fintype σ] [DecidableEq σ]

noncomputable def transferC (U D : Matrix σ σ F) (x u v : MatrixSlot σ) : F :=
  match x with
  | .inl (i,j) => eQuadratic U D i j u v
  | .inr (i,j) => eQuadratic U D i j u v + pQuadratic U i j u v

/-- Construct the excursion and prefix matrices simultaneously by coefficient
recursion. This establishes existence independent of any walk model. -/
noncomputable def transferPair (U D : Matrix σ σ F) :
    Matrix σ σ F⟦X⟧ × Matrix σ σ F⟦X⟧ :=
  let v := quadraticSeries (slotEval (1 : Matrix σ σ F) 1) (transferC U D)
  (fun i j => v (.inl (i,j)), fun i j => v (.inr (i,j)))

theorem transferPair_spec (U D : Matrix σ σ F) :
    let (E,P) := transferPair U D
    E = 1 + (PowerSeries.X : F⟦X⟧) • (PowerSeries.C.mapMatrix U * E *
      PowerSeries.C.mapMatrix D * E) ∧
    P = E + (PowerSeries.X : F⟦X⟧) • (E * PowerSeries.C.mapMatrix U * P) := by
  let a := slotEval (1 : Matrix σ σ F) 1
  let c := transferC U D
  let Q := quadraticSeries a c
  let E := (transferPair U D).1
  let P := (transferPair U D).2
  have he (i j : σ) : Q (.inl (i,j)) = E i j := rfl
  have hp (i j : σ) : Q (.inr (i,j)) = P i j := rfl
  have hQ (v : MatrixSlot σ) : Q v = slotEval E P v := by
    rcases v with (⟨i,j⟩ | ⟨i,j⟩)
    · exact he i j
    · exact hp i j
  change E = 1 + (PowerSeries.X : F⟦X⟧) • (PowerSeries.C.mapMatrix U * E *
      PowerSeries.C.mapMatrix D * E) ∧
    P = E + (PowerSeries.X : F⟦X⟧) • (E * PowerSeries.C.mapMatrix U * P)
  have HE : E = 1 + (PowerSeries.X : F⟦X⟧) •
      (PowerSeries.C.mapMatrix U * E * PowerSeries.C.mapMatrix D * E) := by
    apply Matrix.ext
    intro i j
    have h := quadraticSeries_spec a c (.inl (i,j))
    change Q (.inl (i,j)) = PowerSeries.C (a (.inl (i,j))) + PowerSeries.X *
      ∑ u, ∑ v, PowerSeries.C (eQuadratic U D i j u v) * Q u * Q v at h
    rw [he] at h
    simp_rw [hQ] at h
    rw [eQuadratic_apply] at h
    simpa [a,slotEval,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul] using h
  refine ⟨HE,?_⟩
  apply Matrix.ext
  intro i j
  have h := quadraticSeries_spec a c (.inr (i,j))
  change Q (.inr (i,j)) = PowerSeries.C (a (.inr (i,j))) + PowerSeries.X *
    ∑ u, ∑ v, PowerSeries.C (eQuadratic U D i j u v + pQuadratic U i j u v) * Q u * Q v at h
  rw [hp] at h
  simp_rw [hQ,map_add,add_mul,Finset.sum_add_distrib] at h
  rw [eQuadratic_apply,pQuadratic_apply] at h
  have heq := congrFun (congrFun HE i) j
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] at heq
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  rw [heq]
  simpa [a,slotEval,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul,mul_add,add_assoc] using h

/-- The prefix equation gives the displayed matrix inverse, not just
a formal equation with an unspecified solution. -/
theorem prefix_matrix_formula (U : Matrix σ σ F) (E P : Matrix σ σ F⟦X⟧)
    (hP : P = E + (PowerSeries.X : F⟦X⟧) • (E * PowerSeries.C.mapMatrix U * P)) :
    P = (1 - (PowerSeries.X : F⟦X⟧) • (E * PowerSeries.C.mapMatrix U))⁻¹ * E := by
  let M := 1 - (PowerSeries.X : F⟦X⟧) • (E * PowerSeries.C.mapMatrix U)
  have hc : (PowerSeries.constantCoeff (R:=F)).mapMatrix M = 1 := by
    rw [show M = 1 - (PowerSeries.X : F⟦X⟧) • (E * PowerSeries.C.mapMatrix U) from rfl,
      map_sub,map_one]
    have H : (PowerSeries.constantCoeff (R:=F)).mapMatrix
        ((PowerSeries.X : F⟦X⟧) • (E * PowerSeries.C.mapMatrix U)) = 0 := by
      ext i j : 2
      simp only [RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,
        map_mul,PowerSeries.constantCoeff_X,zero_mul,Matrix.zero_apply]
    rw [H, sub_zero]
  have hund : IsUnit M.det := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [(PowerSeries.constantCoeff (R:=F)).map_det, hc, Matrix.det_one]
    exact isUnit_one
  have hmp : M * P = E := by
    dsimp only [M]
    rw [sub_mul,one_mul,Matrix.smul_mul]
    apply sub_eq_iff_eq_add.mpr
    exact hP
  change P = M⁻¹ * E
  calc
    P = M⁻¹ * (M * P) := (Matrix.nonsing_inv_mul_cancel_left M P hund).symm
    _ = _ := congrArg (M⁻¹ * ·) hmp

end KiwiLean.Wave13_4
