import KiwiLean.R420.CircuitChamberInertia
import KiwiLean.R420.CircuitArrangement

/-! # Exact signed transport at a single wall in every degree
The two physical traces live on fixed, possibly unequal sets of vertices.
The supports approach the critical wall from opposite sides, not by an
iterated-limit argument. At a jumping degree the nonface witness selects
one sign; otherwise the saturated wall form is common to both sides. -/
noncomputable section
namespace KiwiLean.R420.Wall
open P26a.FaceRing P26a.FaceRing.Canonical Signature MvPolynomial Module Filter
open scoped Topology
set_option autoImplicit false
variable {V W U : Type*} [Fintype V] [Fintype W] [Fintype U]
  {d : ℕ} {θ : Fin d→V→ℝ}
local notation "M" => MvPolynomial V ℝ

theorem local_index_transport {f : W→V} {g : U→V} (i₀ : Function.Injective f) (i₁ : Function.Injective g)
    (Δ : Complex W) (Γ : Complex U) (ip : Interpolates Δ (rowOn θ f)) (iq : Interpolates Γ (rowOn θ g))
    (tr : Canonical.Ring Δ (rowOn θ f)→ₗ[ℝ] ℝ) (τ : Canonical.Ring Γ (rowOn θ g)→ₗ[ℝ] ℝ)
    (c : V→ℝ) (α μ : ℝ) (cp : 0<α) (factor : ∀p : M,p.IsHomogeneous d →
      ambientTrace i₀ Δ tr p-α*ambientTrace i₁ Γ τ p=μ*aeval c p)
    (t b : V→ℝ) (wall : value c t=0) (dir : 0<value c b)
    (i r : ℕ) (size : i+i+r=d) (w : V) (nw : c w≠0) (S : Finset V)
    (missing : ¬sideFace g Γ S) (weights : ∀j∈S,c j≠0)
    (orientation : 0<(-1:ℝ)^S.card*μ) (short : S.card ≤ (d+1)/2)
    (same : i<S.card → finrank ℝ (Grade (linear Δ (rowOn θ f)) i)=finrank ℝ (Grade (linear Γ (rowOn θ g)) i))
    (full : finrank ℝ (ghostRaw i₁ Γ t τ i r).range=finrank ℝ (Grade (linear Γ (rowOn θ g)) i)) :
    ∀ᶠ h : ℝ in 𝓝 0,0<h →
      let G := ghostRaw i₀ Δ (t+h • b) tr i r
      let B := ghostRaw i₁ Γ (t+h • (-b)) τ i r
      pos G=pos B+(if S.card≤ i ∧ (i-S.card)%2=0 then 1 else 0) ∧
      neg G=neg B+(if S.card≤ i ∧ (i-S.card)%2=1 then 1 else 0) := by
  let _ := finite_reps V i
  let G := fun s=>ghostRaw i₀ Δ s tr i r
  let B := fun s=>ghostRaw i₁ Γ s τ i r
  have move (v : V→ℝ) : Tendsto (fun h : ℝ=>t+h • v) (𝓝 0) (𝓝 t) := by
    have q : Continuous (fun h : ℝ=>t+h • v) := by fun_prop
    simpa only [zero_smul,add_zero] using q.continuousAt.tendsto (x:=0)
  have ss := ghost_wall_stable i₁ Γ iq t τ i r full
  have bs := (move b).eventually ss
  have bu := (move (-b)).eventually ss
  by_cases hit : S.card≤ i
  · filter_upwards [bs,bu] with h es eu
    intro hp
    have posval : 0<value c (t+h • b) := by
      rw [←equation_val, map_add,map_smul,smul_eq_mul,equation_val,wall,zero_add,equation_val]
      exact mul_pos hp dir
    have hpos := signed_jump_counts i₀ i₁ Δ Γ tr τ c α μ cp factor (t+h • b) i r size w nw S missing weights hit orientation posval
    dsimp only
    simp only [hit,true_and]
    exact ⟨hpos.1.trans (congrArg (·+_) (es.1.trans eu.1.symm)),
      hpos.2.trans (congrArg (·+_) (es.2.trans eu.2.symm))⟩
  have nonmiddle : r≠0 := by omega
  have eq : G t = α • B t := by
    ext x y
    rw [LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul]
    have j := rank_one_raw i₀ i₁ Δ Γ tr τ c α μ factor t i r size x y
    simpa only [wall,zero_pow nonmiddle,mul_zero,zero_mul,add_zero] using j
  have sc := positive_scale_inertia (B t) α cp
  rw [←eq] at sc
  have symG (x y) : G t x y=G t y x := raw_symm _ _
  have symB (x y) : B t x y=B t y x := raw_symm _ _
  have max : finrank ℝ (G t).range=finrank ℝ (Grade (linear Δ (rowOn θ f)) i) := by
    rw [←Signature.sum symG,sc.1,sc.2,Signature.sum symB,full,same (by omega)]
  have gp := (move b).eventually (ghost_wall_stable i₀ Δ ip t tr i r max)
  filter_upwards [gp,bu] with h ex eu
  intro _
  dsimp only
  simp only [hit,false_and,ite_false,add_zero]
  exact ⟨ex.1.trans (sc.1.trans eu.1.symm),ex.2.trans (sc.2.trans eu.2.symm)⟩

#print axioms local_index_transport
end KiwiLean.R420.Wall
