import KiwiLean.S0004.ClusterVolume
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-! Exact Dirichlet Green determinant and Jacobian for clustered sites in S0004. -/
namespace KiwiLean.S0004

open MeasureTheory Set Filter Matrix
open scoped BigOperators Topology

/-- Jacobian for a linearly parametrized set of slope drops. This applies also
to singular parametrizations; the real volume is multiplied by |det G|. -/
lemma real_volume_matrix_image {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℝ) (D : Set (ι → ℝ)) :
    volume.real (G.toLin' '' D) = |G.det| * volume.real D := by
  simp only [measureReal_def, Measure.addHaar_image_linearMap, LinearMap.det_toLin',
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]

private lemma det_last_elim {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (i : Fin n) (c : ℝ)
    (hrow : ∀ j : Fin n, M (Fin.last n) j.castSucc + c * M i.castSucc j.castSucc = 0) :
    M.det = (M (Fin.last n) (Fin.last n) + c * M i.castSucc (Fin.last n)) *
      (M.submatrix Fin.castSucc Fin.castSucc).det := by
  let z := Fin.last n
  let B := M.updateRow z (M z + c • M i.castSucc)
  have heq : B.det = M.det :=
    M.det_updateRow_add_smul_self (ne_of_gt i.castSucc_lt_last) c
  have hoff (j : Fin n) : B z j.castSucc = 0 := by
    simpa [B,Matrix.updateRow_self,Pi.add_apply,Pi.smul_apply,smul_eq_mul] using hrow j
  have hdiag : B z z = M z z + c*M i.castSucc z := by
    simp [B,Matrix.updateRow_self,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have hminor : B.submatrix z.succAbove z.succAbove =
      M.submatrix Fin.castSucc Fin.castSucc := by
    ext j k
    simp only [z,Fin.succAbove_last,Matrix.submatrix_apply]
    change M.updateRow (Fin.last n) _ j.castSucc k.castSucc = _
    rw [Matrix.updateRow_ne (ne_of_lt j.castSucc_lt_last)]
  calc
    M.det = B.det := heq.symm
    _ = _ := by
      rw [Matrix.det_succ_row B z, Fin.sum_univ_castSucc]
      rw [Finset.sum_eq_zero (fun j _ => by rw [hoff j]; ring),zero_add,hminor,hdiag]
      have hsign : (-1 : ℝ) ^ ((z : ℕ)+(z : ℕ)) = 1 := by rw [← two_mul, pow_mul]; simp
      rw [hsign,one_mul]

/-- Green matrix restricted to the first n interior sites of x. -/
noncomputable def siteGreen (n : ℕ) (a b : ℝ) (x : ℕ → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => chainGreen a b (x i.val) (x j.val)

/-- At the last node a single row elimination leaves the leading principal
matrix unchanged, and the final pivot has this exact gap formula. -/
theorem siteGreen_det_step (n : ℕ) (a b : ℝ) (x : ℕ → ℝ)
    (hx : Monotone x) (hab : a < b) (hb : x n < b) :
    (siteGreen (n+2) a b x).det =
      ((x (n+1)-x n) * (b-x (n+1))/(b-x n)) * (siteGreen (n+1) a b x).det := by
  let M := siteGreen (n+2) a b x
  let c := -((b-x (n+1))/(b-x n))
  have hd := (sub_pos.mpr hb).ne'
  have ht := (sub_pos.mpr hab).ne'
  have hrow (j : Fin (n+1)) :
      M (Fin.last (n+1)) j.castSucc + c * M (Fin.last n).castSucc j.castSucc = 0 := by
    have hj : x j.val ≤ x n := hx (by omega)
    have hj' : x j.val ≤ x (n+1) := hx (by omega)
    change chainGreen a b (x (n+1)) (x j.val) + c * chainGreen a b (x n) (x j.val) = 0
    simp only [chainGreen,min_eq_right hj',max_eq_left hj',min_eq_right hj,max_eq_left hj,c]
    field_simp
    ring
  have H := det_last_elim M (Fin.last n) c hrow
  have hminor : M.submatrix Fin.castSucc Fin.castSucc = siteGreen (n+1) a b x := rfl
  rw [hminor] at H
  refine H.trans ?_
  congr 1
  change chainGreen a b (x (n+1)) (x (n+1)) + c * chainGreen a b (x n) (x (n+1)) = _
  have hn := hx (Nat.le_succ n)
  simp only [chainGreen,min_self,max_self,min_eq_left hn,max_eq_right hn,c]
  field_simp
  ring

/-- Exact determinant, for one or more interior sites. -/
theorem siteGreen_det (n : ℕ) (a b : ℝ) (x : ℕ → ℝ)
    (hx : Monotone x) (hab : a < b) (hb : x n < b) :
    (siteGreen (n+1) a b x).det =
      (x 0-a) * (∏ j ∈ Finset.range n, (x (j+1)-x j)) * (b-x n)/(b-a) := by
  induction n with
  | zero =>
    rw [Matrix.det_fin_one]
    simp [siteGreen,chainGreen]
  | succ n ih =>
    have hbn := (hx (Nat.le_succ n)).trans_lt hb
    rw [siteGreen_det_step n a b x hx hab hbn, ih hbn,Finset.prod_range_succ]
    have hn' := (sub_pos.mpr hbn).ne'
    have hba := (sub_pos.mpr hab).ne'
    field_simp

/-- Parametrize feasible height vectors by nonnegative slope drops, as in §4. -/
noncomputable def greenHeightSet (n : ℕ) (a b : ℝ) (x : ℕ → ℝ) (U : Fin n → ℝ) :
    Set (Fin n → ℝ) := (siteGreen n a b x).toLin' '' dropPolytope (siteGreen n a b x) U

/-- The nonzero factor in the scaled Green determinant. -/
noncomputable def gapsProd (z : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n, (z (j+1) - z j)

lemma gapsProd_pos (z : ℕ → ℝ) (hz : StrictMono z) (n : ℕ) : 0 < gapsProd z n :=
  Finset.prod_pos fun i _ => sub_pos.mpr (hz (Nat.lt_succ_self i))

/-- Green-coordinate cluster asymptotic, with the Jacobian included. There
are n+1 interior sites and the natural scale of their height volume is ε^n.
No condition of strict positivity is imposed on the limiting ceiling. -/
theorem tendsto_scaled_greenHeightSet (n : ℕ) (a s b h : ℝ)
    (has : a < s) (hsb : s < b) (hh : 0 ≤ h)
    (z : ℕ → ℝ) (hz : StrictMono z) (U : ℝ → Fin (n+1) → ℝ)
    (hu : ∀ i, Tendsto (fun e => U e i) (𝓝[>] (0:ℝ)) (𝓝 h))
    (hu0 : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ i, 0 ≤ U e i) :
    let γ := (s-a)*(b-s)/(b-a)
    Tendsto (fun e => volume.real (greenHeightSet (n+1) a b (fun j => s+e*z j) (U e)) / e^n)
      (𝓝[>] (0:ℝ)) (𝓝 ((γ*gapsProd z n) *
        ((h/γ)^(n+1)*volume.real (dropSimplex (ι := Fin (n+1)) 1)))) := by
  dsimp only
  let x := fun (e : ℝ) j => s+e*z j
  let g := fun e => (x e 0-a)*gapsProd z n*(b-x e n)/(b-a)
  let γ := (s-a)*(b-s)/(b-a)
  have he : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hx (j : ℕ) : Tendsto (fun e => x e j) (𝓝[>] (0:ℝ)) (𝓝 s) := by
    simpa [x] using (tendsto_const_nhds (x := s)).add (he.mul_const (z j))
  have hg : Tendsto g (𝓝[>] 0) (𝓝 (γ*gapsProd z n)) := by
    have H := ((((hx 0).sub_const a).mul_const (gapsProd z n)).mul
      ((tendsto_const_nhds (x := b)).sub (hx n))).div_const (b-a)
    have heq : γ*gapsProd z n = (s-a)*gapsProd z n*(b-s)/(b-a) := by dsimp [γ]; ring
    rw [heq]
    exact H
  have hv := tendsto_clustered_green_volume (ι := Fin (n+1)) (fun e i => x e i.val)
    U has hsb hh (fun i => hx i.val) hu hu0
  simp only [Fintype.card_fin] at hv
  have hab := has.trans hsb
  refine (hg.mul hv).congr' ?_
  have h1 : ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e := self_mem_nhdsWithin
  filter_upwards [h1,(hx 0).eventually_const_lt has,(hx n).eventually_lt_const hsb] with e he0 hxa hxb
  have hm : Monotone (x e) := fun _ _ hij =>
    add_le_add (le_refl s) (mul_le_mul_of_nonneg_left (hz.monotone hij) he0.le)
  have hgap : (∏ j ∈ Finset.range n, (x e (j+1)-x e j)) = e^n * gapsProd z n := by
    simp only [x,gapsProd,add_sub_add_left_eq_sub, ← mul_sub,Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_range]
  have hdet := siteGreen_det n a b (x e) hm hab hxb
  rw [hgap] at hdet
  have hdt : 0 < (siteGreen (n+1) a b (x e)).det := by
    rw [hdet]
    exact div_pos (mul_pos (mul_pos (sub_pos.mpr hxa)
      (mul_pos (pow_pos he0 _) (gapsProd_pos z hz n))) (sub_pos.mpr hxb)) (sub_pos.mpr hab)
  change g e * volume.real (dropPolytope (siteGreen (n+1) a b (x e)) (U e)) =
    volume.real (greenHeightSet (n+1) a b (x e) (U e)) / e^n
  rw [greenHeightSet, real_volume_matrix_image,abs_of_pos hdt,hdet,eq_div_iff (pow_ne_zero _ he0.ne')]
  dsimp [g]
  ring

end KiwiLean.S0004
