import KiwiLean.R420.CircuitRankOneRaw
import KiwiLean.R420.InertiaRankOne

/-! # The missing simplex gives an actual all-support radical witness

At every jumping degree a multiple of the smaller-side nonface is killed in
the smaller physical quotient, but evaluation at the circuit relation is
nonzero. Consequently the larger raw rank increases by exactly one and the
previously derived coefficient sign selects its inertia index. No generic
rank assumption on the larger side, including the unweighted middle, is used.
-/
noncomputable section
namespace KiwiLean.R420.Wall
open P26a.FaceRing P26a.FaceRing.Canonical Signature MvPolynomial Module
set_option autoImplicit false
variable {V W U : Type*} [Fintype V] [Fintype W] [Fintype U]
    {d : ℕ} {θ : Fin d→V→ℝ}
local notation "M" => MvPolynomial V ℝ

theorem actual_jump_witness {g : U→V} (inj : Function.Injective g) (Γ : Complex U)
    (τ : Canonical.Ring Γ (rowOn θ g)→ₗ[ℝ] ℝ) (s c : V→ℝ)
    (w : V) (nw : c w≠0) (S : Finset V) (missing : ¬sideFace g Γ S)
    (weights : ∀j∈S,c j≠0) (i r : ℕ) (hle : S.card≤ i) :
    ∃ z : Reps V i, z∈(ghostRaw inj Γ s τ i r).ker ∧ evalReps c i z≠0 := by
  let p : M := Anchored.product S*(X w)^(i-S.card)
  have hom : p.IsHomogeneous i := by
    have q := IsHomogeneous.prod S X (fun _=>1) (fun v _=>isHomogeneous_X ℝ v)
    have a : (Anchored.product S : M).IsHomogeneous S.card := by simpa [Anchored.product] using q
    have b := (isHomogeneous_X ℝ w).pow (i-S.card)
    simp only [one_mul] at b
    simpa [Nat.add_sub_of_le hle] using a.mul b
  let z : Reps V i := ⟨p,(mem_homogeneousSubmodule _ _).mpr hom⟩
  refine ⟨z,LinearMap.mem_ker.mpr ?_,?_⟩
  · ext y
    rw [ghostRaw_poly]
    change (-1:ℝ)^i*ambientTrace inj Γ τ ((form s)^r*(Anchored.product S*(X w)^(i-S.card))*y.val)=0
    rw [show (form s)^r*(Anchored.product S*(X w)^(i-S.card))*y.val=
      Anchored.product S*((form s)^r*(X w)^(i-S.card)*y.val) by ac_rfl,
      ambient_dead inj Γ τ missing,mul_zero]
  change aeval c p ≠0
  have eq : aeval c p=(∏j∈S,c j)*(c w)^(i-S.card) := by simp [p,Anchored.product]
  rw [eq]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr weights) (pow_ne_zero _ nw)

theorem physical_jump_indices {f : W→V} {g : U→V} (i₀ : Function.Injective f) (i₁ : Function.Injective g)
    (Δ : Complex W) (Γ : Complex U) (tr : Canonical.Ring Δ (rowOn θ f)→ₗ[ℝ] ℝ)
    (τ : Canonical.Ring Γ (rowOn θ g)→ₗ[ℝ] ℝ) (c : V→ℝ) (α μ : ℝ) (hp : 0<α)
    (factor : ∀p : M,p.IsHomogeneous d →
      ambientTrace i₀ Δ tr p-α*ambientTrace i₁ Γ τ p=μ*aeval c p)
    (s : V→ℝ) (i r : ℕ) (size : i+i+r=d) (w : V) (nw : c w≠0) (S : Finset V)
    (missing : ¬sideFace g Γ S) (weights : ∀j∈S,c j≠0) (hle : S.card≤ i)
    (coef : (-1:ℝ)^i*μ*(value c s)^r≠0) :
    let G := ghostRaw i₀ Δ s tr i r
    let B := ghostRaw i₁ Γ s τ i r
    finrank ℝ G.range=finrank ℝ B.range+1 ∧
      (0<(-1:ℝ)^i*μ*(value c s)^r → pos G=pos B+1 ∧ neg G=neg B) ∧
      ((-1:ℝ)^i*μ*(value c s)^r<0 → pos G=pos B ∧ neg G=neg B+1) := by
  let _ := finite_reps V i
  let G := ghostRaw i₀ Δ s tr i r
  let B := ghostRaw i₁ Γ s τ i r
  let a := (-1:ℝ)^i*μ*(value c s)^r
  let φ := evalReps c i
  let P := α • B
  have orig (x y : Reps V i) : B x y=B y x := raw_symm _ _
  have ps (x y : Reps V i) : P x y=P y x := congrArg (α*·) (orig x y)
  have gs (x y : Reps V i) : G x y=G y x := raw_symm _ _
  have step (x y : Reps V i) : G x y=P x y+a*φ x*φ y :=
    rank_one_raw i₀ i₁ Δ Γ tr τ c α μ factor s i r size x y
  obtain ⟨z,ker,nz⟩ := actual_jump_witness i₁ Γ τ s c w nw S missing weights i r hle
  have pk : z∈P.ker := by
    apply LinearMap.mem_ker.mpr
    change α • (B z)=0
    rw [show B z=0 from LinearMap.mem_ker.mp ker,smul_zero]
  have jump := rank_one_of_radical ps step coef pk nz
  have scale := positive_scale_inertia B α hp
  have rank : finrank ℝ P.range=finrank ℝ B.range := by
    rw [←Signature.sum ps,←Signature.sum orig,scale.1,scale.2]
  have scaled : Inertia P (pos B) (neg B) := ⟨scale.1,scale.2⟩
  have diag (x : Reps V i) : G x x=P x x+a*(φ x)^2 := by rw [step];ring
  exact ⟨jump.trans (congrArg (·+1) rank),fun pos=>scaled.add_positive ps gs diag pos.le jump,
    fun neg=>scaled.add_negative ps gs diag neg.le jump⟩

#print axioms actual_jump_witness
#print axioms physical_jump_indices
end KiwiLean.R420.Wall
