import KiwiLean.R420.CircuitIndexPrediction

/-! # Exact raw index predictions are equivalent to primitive positivity

This is on the physical face ring and works for any strictly positive
volume support whose hard Lefschetz maps are known. In particular it is
not an implication from an assumed current-dimensional HR theorem. -/
noncomputable section
namespace KiwiLean.R420.Wall
open P26a.FaceRing P26a.FaceRing.Canonical Signature Module Origin
set_option autoImplicit false
variable {W : Type*} [Fintype W] {d : ℕ} (Δ : Complex W) (θ : Fin d→W→ℝ)
    (s : W→ℝ) (tr : Canonical.Ring Δ θ→ₗ[ℝ] ℝ)
local notation "U" => linear Δ θ
local notation "l" => descend Δ θ s
local notation "A" => Canonical.Ring Δ θ

theorem grade_zero_sign (vol : 0<tr (l^d)) (a : A) (ha : a∈U^0) (nz : a≠0) :
    0<tr (l^d*a*a) := by
  rw [pow_zero U,Submodule.one_eq_span,Submodule.mem_span_singleton] at ha
  obtain ⟨x,rfl⟩ := ha
  have xn : x≠0 := fun h=>nz (by rw [h,zero_smul])
  rw [mul_smul_comm,mul_one,mul_smul_comm,smul_smul,mul_one,map_smul,smul_eq_mul]
  exact mul_pos (mul_self_pos.mpr xn) vol

theorem initial_index_prediction (ip : Interpolates Δ θ) (soc : Socle U d tr)
    (vol : 0<tr (l^d)) (reg : Regular (U^0) (l^d)) : correctIndices Δ θ tr s 0 d := by
  let _ := Canonical.finite ip
  let _ := finite_reps W 0
  let B := signed U l tr 0 d
  have full : Positive B ⊤ := by
    intro x _ nz
    change 0<(-1:ℝ)^0*tr (l^d*x.val*x.val)
    rw [pow_zero,one_mul]
    exact grade_zero_sign Δ θ s tr vol _ x.property (fun e=>nz (Subtype.ext e))
  have lb : finrank ℝ (Grade U 0)≤pos B := by
    simpa only [pos,finrank_top] using positive_bound full
  have ri := raw_indices (i:=0) (r:=d) (t:=s) (tr:=tr) ip
  have add := (Signature.sum (B:=rawSigned Δ θ s tr 0 d) raw_symm).trans (raw_rank ip soc (by omega) reg)
  have bound : finrank ℝ (Grade U 0)≤pos (rawSigned Δ θ s tr 0 d) := ri.1.symm ▸ lb
  obtain ⟨p,n⟩ := expected_initial (physicalHilbert Δ θ)
  unfold correctIndices
  rw [p,n]
  change ((pos _ : ℕ) : ℤ)=(finrank ℝ (Grade U 0) : ℤ) ∧ ((neg _ : ℕ) : ℤ)=0
  omega

theorem signed_predictions_iff (ip : Interpolates Δ θ) (soc : Socle U d tr)
    (vol : 0<tr (l^d)) (reg : ∀ i r,i+i+r=d → Regular (U^i) (l^r)) :
    (∀ i r,i+i+r=d → correctIndices Δ θ tr s i r) ↔
    (∀ i r,i+i+r=d → ∀a∈U^i,l^(r+1)*a=0 → a≠0 →
       0<(-1:ℝ)^i*tr (l^r*a*a)) := by
  constructor
  · intro predictions i r deg
    cases i with
    | zero =>
      have er : r=d := by omega
      subst r
      intro a ha _ nz
      rw [pow_zero,one_mul]
      exact grade_zero_sign Δ θ s tr vol a ha nz
    | succ i =>
      have sz : i+i+(r+2)=d := by omega
      apply (raw_primitive_iff ip soc deg (reg _ _ deg) (reg _ _ sz)).mpr
      have neg := (predictions _ _ deg).2
      have pos := (predictions _ _ sz).1
      have alt := (expected_succ (physicalHilbert Δ θ) i).1
      omega
  intro signs i
  induction i with
  | zero =>
    intro r deg
    have e : r=d := by omega
    subst r
    exact initial_index_prediction Δ θ s tr ip soc vol (reg _ _ (by omega))
  | succ i ih =>
    intro r deg
    have sz : i+i+(r+2)=d := by omega
    have eq := (raw_primitive_iff ip soc deg (reg _ _ deg) (reg _ _ sz)).mp (signs _ _ deg)
    have old := (ih _ sz).1
    have alt := (expected_succ (physicalHilbert Δ θ) i).1
    let _ := finite_reps W (i+1)
    have sum := (Signature.sum (B:=rawSigned Δ θ s tr (i+1) r) raw_symm).trans (raw_rank ip soc deg (reg _ _ deg))
    have pred := expected_sum (physicalHilbert Δ θ) (i+1)
    change _ = (finrank ℝ (Grade U (i+1)) : ℤ) at pred
    unfold correctIndices
    omega

#print axioms signed_predictions_iff
end KiwiLean.R420.Wall
