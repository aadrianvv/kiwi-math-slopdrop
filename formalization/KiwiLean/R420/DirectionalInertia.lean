import KiwiLean.R420.InertiaPull
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A positive first-order change in a radical direction forces an extra positive
index. We rescale the positive subspace by s and vary the form by s², so the
rescaled pairing remains continuous through s=0. No rank-one factorization
of the perturbation is needed. -/
noncomputable section
namespace KiwiLean.R420.Signature
open Module Filter Topology
set_option autoImplicit false
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {B D : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}

theorem directional_positive (sym : ∀ x y, B x y = B y x)
    {z : E} (hz : z ∈ B.ker) (hp : 0 < D z z) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, pos B + 1 ≤ pos (B + s^2 • D) := by
  obtain ⟨P,pr,pp⟩ := (own B).spaces.1
  let U : P × ℝ →ₗ[ℝ] E := P.subtype.comp (LinearMap.fst ℝ P ℝ)
  let L (s : ℝ) : P × ℝ →ₗ[ℝ] E := s • U + (LinearMap.snd ℝ P ℝ).smulRight z
  let F (s : ℝ) : (P × ℝ) →ₗ[ℝ] (P × ℝ) →ₗ[ℝ] ℝ :=
    B.compl₁₂ U U + D.compl₁₂ (L s) (L s)
  have ua (x : P × ℝ) : U x = x.1.val := rfl
  have la (s : ℝ) (x : P × ℝ) : L s x = s • U x + x.2 • z := rfl
  have fa (s : ℝ) (x y : P × ℝ) : F s x y = B (U x) (U y) + D (L s x) (L s y) := rfl
  have expand (s : ℝ) (x y : P × ℝ) :
      F s x y = B (U x) (U y) + (s*s*D (U x) (U y) +
       s*y.2*D (U x) z + x.2*s*D z (U y) + x.2*y.2*D z z) := by
    rw [fa,la,la]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  have cont (x y : P × ℝ) : Continuous (fun s => F s x y) := by
    simp_rw [expand]
    fun_prop
  have p0 : Positive (F 0) (⊤ : Submodule ℝ (P × ℝ)) := by
    intro x _ ne
    rw [expand]
    simp only [zero_mul,mul_zero,zero_add]
    have h1 : 0 ≤ B (U x) (U x) := pp.nonneg _ x.1.property
    have h2 : 0 ≤ x.2*x.2*D z z := mul_nonneg (mul_self_nonneg _) hp.le
    by_cases h : x.1 = 0
    · have h' : x.2 ≠ 0 := fun h' => ne (Prod.ext h h')
      exact add_pos_of_nonneg_of_pos h1 (mul_pos (mul_self_pos.mpr h') hp)
    · apply add_pos_of_pos_of_nonneg _ h2
      exact pp _ x.1.property (fun e => h (Subtype.ext e))
  have ev := open_positive cont p0
  have z0 : B z = 0 := LinearMap.mem_ker.mp hz
  have cross (u : E) : B u z = 0 := by rw [sym,z0]; rfl
  filter_upwards [ev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s h sp
  have ss : 0 < s*s := mul_pos sp sp
  have eq (x : P × ℝ) : (B + s^2 • D) (L s x) (L s x) = s*s* F s x x := by
    change B (L s x) (L s x) + s^2 * D (L s x) (L s x) = _
    have hB : B (L s x) (L s x) = s*s*B (U x) (U x) := by
      rw [la]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        cross, z0, LinearMap.zero_apply, mul_zero, add_zero]
      ring
    rw [fa,hB]
    ring
  have pc : pos (F s) ≤ pos (B + s^2 • D) :=
    compare (L:=L s) (fun x hx => by rw [eq]; exact mul_pos ss hx)
  have dim := positive_bound h
  rw [finrank_top, Module.finrank_prod, finrank_self, pr] at dim
  exact dim.trans pc

theorem directional_negative (sym : ∀ x y, B x y = B y x)
    {z : E} (hz : z ∈ B.ker) (hp : D z z < 0) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, neg B + 1 ≤ neg (B + s^2 • D) := by
  have nSym (x y : E) : (-B) x y = (-B) y x := by
    change -B x y = -B y x
    rw [sym]
  have nKer : z ∈ (-B).ker := by
    rw [LinearMap.mem_ker, LinearMap.neg_apply, neg_eq_zero]
    exact LinearMap.mem_ker.mp hz
  have nPos : 0 < (-D) z z := neg_pos.mpr hp
  filter_upwards [directional_positive nSym nKer nPos] with s h
  have eq : -B + s^2 • (-D) = -(B + s^2 • D) := by
    ext x y
    change -B x y + s^2 * (-D x y) = -(B x y + s^2*D x y)
    ring
  rw [eq] at h
  simpa only [pos, neg, LinearMap.BilinMap.toQuadraticMap_neg, sigPos_neg] using h

theorem directional_indices (sym : ∀ x y, B x y = B y x)
    (symD : ∀ x y, D x y = D y x) {z : E} (hz : z ∈ B.ker) (hp : D z z ≠ 0) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, finrank ℝ (B + s^2 • D).range = finrank ℝ B.range+1 →
    (pos (B+s^2 • D) = pos B + if 0 < D z z then 1 else 0) ∧
    (neg (B+s^2 • D) = neg B + if D z z < 0 then 1 else 0) := by
  let A (s : ℝ) := B+s^2 • D
  have c (x y : E) : Continuous (fun s => A s x y) := by
    change Continuous (fun s : ℝ => B x y + s^2*D x y)
    fun_prop
  have low := (lower_open (A:=A) (a:=0) c).filter_mono
    (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have symA (s : ℝ) (x y : E) : A s x y = A s y x := by
    change B x y + s^2 * D x y = B y x + s^2 * D y x
    rw [sym,symD]
  have az : A 0 = B := by simp [A]
  rw [az] at low
  rcases lt_or_gt_of_ne hp with hn | hp
  · filter_upwards [low,directional_negative sym hz hn] with s lo h rank
    rw [ite_eq_right hn.not_gt,ite_eq_left hn]
    change pos B ≤ pos (A s) ∧ neg B ≤ neg (A s) at lo
    have r := (sum (symA s)).trans (rank.trans (congrArg (·+1) (sum sym).symm))
    change pos (A s)+neg (A s) = pos B+neg B+1 at r
    change neg B+1 ≤ neg (A s) at h
    change pos (A s)=pos B+0 ∧ neg (A s)=neg B+1
    omega
  · filter_upwards [low,directional_positive sym hz hp] with s lo h rank
    rw [ite_eq_left hp,ite_eq_right hp.not_gt]
    change pos B ≤ pos (A s) ∧ neg B ≤ neg (A s) at lo
    have r := (sum (symA s)).trans (rank.trans (congrArg (·+1) (sum sym).symm))
    change pos (A s)+neg (A s) = pos B+neg B+1 at r
    change pos B+1 ≤ pos (A s) at h
    change pos (A s)=pos B+1 ∧ neg (A s)=neg B+0
    omega

#print axioms directional_positive
#print axioms directional_negative
#print axioms directional_indices
end KiwiLean.R420.Signature
