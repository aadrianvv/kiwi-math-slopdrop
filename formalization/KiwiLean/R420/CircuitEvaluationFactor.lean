module

public import KiwiLean.R420.CircuitAnchoredCancellation
public import KiwiLean.R420.CircuitWeights

/-! # The entire top trace of a one-circuit jump is point evaluation

If a degree-d functional kills every angular multiple that interpolates
on the circuit, its values on all degree-d polynomials are a single
constant times evaluation at the signed circuit relation. This is not
restricted to wall multiples; in even middle degree it still gives a
rank-one difference of the two unweighted pairings. -/
public section
noncomputable section
namespace KiwiLean.R420.Wall
open MvPolynomial
set_option autoImplicit false
variable {V : Type*} [Fintype V] {d : ℕ} {θ : Fin d→V→ℝ}
    {C : Finset V} {w : V} {c : V→ℝ}
local notation "M" => MvPolynomial V ℝ
local notation "H" => (Submodule.span ℝ (Set.range θ))

@[expose] def circuitValue (c : V→ℝ) : (V→ℝ)→ₗ[ℝ] ℝ where
  toFun := value c
  map_add' a b := by simp [value,add_mul,Finset.sum_add_distrib]
  map_smul' z a := by simp [value,Finset.mul_sum,mul_assoc]

@[expose] def traceForm : (V→ℝ)→ₗ[ℝ] M where
  toFun := Anchored.linear
  map_add' a b := by simp [Anchored.linear,add_smul,Finset.sum_add_distrib]
  map_smul' z a := by simp [Anchored.linear,mul_smul,Finset.smul_sum]

theorem fit_of_value_zero (circ : NormalizedRelation θ C w c) (fit : DeleteFit θ C)
    (b : V→ℝ) (zero : value c b=0) :
    ∃ h∈H,∀j∈C,h j=b j := by
  obtain ⟨h,hm,co⟩ := fit w circ.center b
  have e := residue_at circ b w hm co
  rw [zero,circ.one,mul_one] at e
  exact ⟨h,hm,fun j hj => by
    by_cases same : j=w
    · exact same ▸ (sub_eq_zero.mp e.symm).symm
    exact co _ hj same⟩

theorem coordinate_collapse (circ : NormalizedRelation θ C w c) (fit : DeleteFit θ C)
    (L : M→ₗ[ℝ] ℝ) (tangent : ∀ b : V→ℝ,(∃ h∈H,∀j∈C,h j=b j) →
      ∀{k : ℕ},k+1=d → ∀ p : M,p.IsHomogeneous k → L (Anchored.linear b*p)=0)
    (j : V) {k : ℕ} (size : k+1=d) (q : M) (hq : q.IsHomogeneous k) :
    L (X j*q)=c j*L (X w*q) := by
  classical
  let δ (v : V) : V→ℝ := Pi.single v (1 : ℝ)
  let a := δ j-c j • δ w
  have ev (v : V) : circuitValue c (δ v)=c v := by
    simp [circuitValue,value,δ,Pi.single_apply,ite_mul]
  have zero : value c a=0 := by
    change circuitValue c (δ j-c j • δ w)=0
    rw [map_sub,map_smul,ev,ev,circ.one,smul_eq_mul,mul_one,sub_self]
  have lin (v : V) : (traceForm (V:=V)) (δ v)=(X v : M) := by
    simp [traceForm,Anchored.linear,δ,Pi.single_apply,ite_smul]
  have kill := tangent a (fit_of_value_zero circ fit a zero) size q hq
  change L (traceForm (δ j-c j • δ w)*q)=0 at kill
  rw [map_sub,map_smul,lin,lin,sub_mul,smul_mul_assoc,map_sub,map_smul,smul_eq_mul,sub_eq_zero] at kill
  exact kill

omit [Fintype V] in
theorem factor_at_point (L : M→ₗ[ℝ] ℝ) (c : V→ℝ) (w : V)
    (coef : ∀ j {k : ℕ},k+1=d → ∀ q : M,q.IsHomogeneous k → L (X j*q)=c j*L (X w*q))
    (p : M) (hp : p.IsHomogeneous d) :
    L p=L ((X w)^d)*(aeval c p) := by
  classical
  let G := homogeneousSubmodule V ℝ 1
  let ev : M→ₐ[ℝ] ℝ := aeval c
  let μ := L ((X w)^d)
  have get : ∀ k≤d,∀q∈G^k,L ((X w)^(d-k)*q)=μ*ev q := by
    intro k
    induction k with
    | zero =>
      intro _ q hq
      rw [pow_zero,Submodule.mem_one] at hq
      obtain ⟨a,rfl⟩ := hq
      rw [Nat.sub_zero,AlgHom.commutes,Algebra.algebraMap_eq_smul_one,mul_smul_comm,mul_one,map_smul]
      change a*μ=μ*a
      exact mul_comm _ _
    | succ k ih =>
      intro size q hq
      let g := d-(k+1)
      let B := L.comp (LinearMap.mul ℝ M ((X w)^g))-μ • ev.toLinearMap
      suffices mem : q∈B.ker by
        exact sub_eq_zero.mp (LinearMap.mem_ker.mp mem)
      apply (show G^(k+1)≤B.ker from ?_) hq
      rw [pow_succ']
      apply Submodule.mul_le.mpr
      intro x hx y hy
      let A := B.comp (LinearMap.mul ℝ M y)
      have small : G ≤ A.ker := by
        dsimp [G]
        rw [homogeneousSubmodule_one_eq_span_X]
        apply Submodule.span_le.mpr
        rintro _ ⟨j,rfl⟩
        apply LinearMap.mem_ker.mpr
        change L ((X w)^g*(y*X j))-μ*ev (y*X j)=0
        apply sub_eq_zero.mpr
        have hom_y : y.IsHomogeneous k := (mem_homogeneousSubmodule _ _).mp (by
          rwa [← homogeneousSubmodule_one_pow])
        have hom := (isHomogeneous_X ℝ w).pow g
        simp only [one_mul] at hom
        have z := coef j (by dsimp [g];omega : (g+k)+1=d) ((X w)^g*y) (hom.mul hom_y)
        have ex : X w*((X w)^g*y)=(X w)^(d-k)*y := by
          rw [show d-k=g+1 by dsimp [g];omega,pow_succ',mul_assoc]
        rw [show (X w)^g*(y*X j)=X j*((X w)^g*y) by ac_rfl,z,ex,ih (by omega) y hy,map_mul]
        change c j*(μ*ev y)=μ*(ev y*aeval c (X j))
        rw [aeval_X]
        ring
      have z := LinearMap.mem_ker.mp (small hx)
      apply LinearMap.mem_ker.mpr
      change B (x*y)=0
      change B (y*x)=0 at z
      rwa [mul_comm]
  have inside : p∈G^d := by
    change p∈homogeneousSubmodule V ℝ 1 ^ d
    rw [homogeneousSubmodule_one_pow]
    exact (mem_homogeneousSubmodule _ _).mpr hp
  simpa only [Nat.sub_self,pow_zero,one_mul] using get d le_rfl p inside

#print axioms coordinate_collapse
#print axioms factor_at_point
end KiwiLean.R420.Wall
