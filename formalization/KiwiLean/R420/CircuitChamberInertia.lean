import KiwiLean.R420.CircuitJumpWitness
import KiwiLean.R420.CircuitStableRank
import KiwiLean.R420.FlipInertiaCount

/-! The two possible local transports. Below the smaller circuit simplex
the wall form already saturates the common physical grade; continuity
then transfers both exact indices. At and above that simplex the actual
missing face forces one new signed index, of the predicted parity.
The common normalized traces are never silently identified. -/
noncomputable section
namespace KiwiLean.R420.Wall
open P26a.FaceRing P26a.FaceRing.Canonical Signature MvPolynomial Module Filter
open scoped Topology
set_option autoImplicit false

theorem jump_coefficient_sign {μ y : ℝ} (i k r : ℕ) (hle : k≤ i)
    (oriented : 0<(-1:ℝ)^k*μ) (yp : 0<y) :
    let a := (-1:ℝ)^i*μ*y^r
    (if (i-k)%2=0 then 0<a else a<0) := by
  let v := (-1:ℝ)^k*μ*y^r
  have vp : 0<v := mul_pos oriented (pow_pos yp _)
  have e : (-1:ℝ)^i*μ*y^r=(-1:ℝ)^(i-k)*v := by
    change _ = _*((-1:ℝ)^k*μ*y^r)
    rw [←mul_assoc,←mul_assoc,←pow_add,Nat.sub_add_cancel hle]
  dsimp only
  rw [e]
  split_ifs with h
  · rw [(Nat.even_iff.mpr h).neg_one_pow,one_mul]
    exact vp
  · have odd : Odd (i-k) := Nat.not_even_iff_odd.mp (fun he=>h (Nat.even_iff.mp he))
    rw [odd.neg_one_pow,neg_one_mul]
    exact neg_neg_of_pos vp

variable {V W U : Type*} [Fintype V] [Fintype W] [Fintype U]
    {d : ℕ} {θ : Fin d→V→ℝ}
local notation "M" => MvPolynomial V ℝ

theorem signed_jump_counts {f : W→V} {g : U→V} (i₀ : Function.Injective f) (i₁ : Function.Injective g)
    (Δ : Complex W) (Γ : Complex U) (tr : Canonical.Ring Δ (rowOn θ f)→ₗ[ℝ] ℝ)
    (τ : Canonical.Ring Γ (rowOn θ g)→ₗ[ℝ] ℝ) (c : V→ℝ) (α μ : ℝ) (hp : 0<α)
    (factor : ∀p : M,p.IsHomogeneous d →
      ambientTrace i₀ Δ tr p-α*ambientTrace i₁ Γ τ p=μ*aeval c p)
    (s : V→ℝ) (i r : ℕ) (size : i+i+r=d) (w : V) (nw : c w≠0) (S : Finset V)
    (missing : ¬sideFace g Γ S) (weights : ∀j∈S,c j≠0) (hle : S.card≤ i)
    (orientation : 0<(-1:ℝ)^S.card*μ) (side : 0<value c s) :
    let G := ghostRaw i₀ Δ s tr i r
    let B := ghostRaw i₁ Γ s τ i r
    pos G=pos B+(if (i-S.card)%2=0 then 1 else 0) ∧
    neg G=neg B+(if (i-S.card)%2=1 then 1 else 0) := by
  have sign := jump_coefficient_sign i S.card r hle orientation side
  by_cases even : (i-S.card)%2=0
  · simp only [even,ite_true] at sign
    have j := physical_jump_indices i₀ i₁ Δ Γ tr τ c α μ hp factor s i r size w nw S missing weights hle sign.ne'
    simpa [even] using j.2.1 sign
  have odd : (i-S.card)%2=1 := by omega
  simp only [even,ite_false] at sign
  have j := physical_jump_indices i₀ i₁ Δ Γ tr τ c α μ hp factor s i r size w nw S missing weights hle sign.ne
  simpa [even,odd] using j.2.2 sign

theorem nonjump_local {f : W→V} {g : U→V} (i₀ : Function.Injective f) (i₁ : Function.Injective g)
    (Δ : Complex W) (Γ : Complex U) (ip : Interpolates Δ (rowOn θ f)) (iq : Interpolates Γ (rowOn θ g))
    (tr : Canonical.Ring Δ (rowOn θ f)→ₗ[ℝ] ℝ) (τ : Canonical.Ring Γ (rowOn θ g)→ₗ[ℝ] ℝ)
    (c : V→ℝ) (α μ : ℝ) (hp : 0<α) (factor : ∀p : M,p.IsHomogeneous d →
      ambientTrace i₀ Δ tr p-α*ambientTrace i₁ Γ τ p=μ*aeval c p)
    (t : V→ℝ) (wall : value c t=0) (i r : ℕ) (size : i+i+r=d) (nonmiddle : r≠0)
    (dims : finrank ℝ (Grade (linear Δ (rowOn θ f)) i)=finrank ℝ (Grade (linear Γ (rowOn θ g)) i))
    (full : finrank ℝ (ghostRaw i₁ Γ t τ i r).range=finrank ℝ (Grade (linear Γ (rowOn θ g)) i)) :
    ∀ᶠ s in 𝓝 t,∀ᶠ u in 𝓝 t, pos (ghostRaw i₀ Δ s tr i r)=pos (ghostRaw i₁ Γ u τ i r) ∧
      neg (ghostRaw i₀ Δ s tr i r)=neg (ghostRaw i₁ Γ u τ i r) := by
  let _ := finite_reps V i
  let G := ghostRaw i₀ Δ t tr i r
  let B := ghostRaw i₁ Γ t τ i r
  have eq : G=α • B := by
    ext x y
    rw [LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul]
    have j := rank_one_raw i₀ i₁ Δ Γ tr τ c α μ factor t i r size x y
    simpa only [wall,zero_pow nonmiddle,mul_zero,zero_mul,add_zero] using j
  have same := positive_scale_inertia B α hp
  rw [←eq] at same
  have other : finrank ℝ G.range=finrank ℝ (Grade (linear Δ (rowOn θ f)) i) := by
    rw [←Signature.sum (show ∀ x y,G x y=G y x from fun _ _=>raw_symm _ _),same.1,same.2,
      Signature.sum (show ∀ x y,B x y=B y x from fun _ _=>raw_symm _ _),full,dims]
  filter_upwards [ghost_wall_stable i₀ Δ ip t tr i r other] with s es
  filter_upwards [ghost_wall_stable i₁ Γ iq t τ i r full] with u eu
  exact ⟨es.1.trans (same.1.trans eu.1.symm),es.2.trans (same.2.trans eu.2.symm)⟩

#print axioms signed_jump_counts
#print axioms nonjump_local
end KiwiLean.R420.Wall
