import KiwiLean.S0141.Main
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# S0141: Lassak's simplex-cycle inequality in an arbitrary inner product space

The Euclidean modules reduce the statement to `Pt d = Fin d → ℝ`, i.e. to ambient dimension
exactly `d`. This file removes that restriction.

`volumeE v` is the intrinsic `d`-volume of the simplex with vertices `v : Fin (d+1) → E`,
computed from the Gram determinant of the differences `v (succ c) - v 0`, so it does not
depend on any ambient dimension. An isometry of `EuclideanSpace ℝ (Fin d)` onto the span of
the difference family transports the Euclidean theorem:

`lassak_simplex_cycle_ambient` states that for a convex body `K = {x | N x ≤ 1}` of the gauge
`N` in any real inner product space `E`, any bound `M` for the intrinsic volumes of the
simplices in `K`, and the cyclic vertices `y` of any nondegenerate `d`-simplex,
`(d+1)^(d+1) vol(S)/M ≤ (∑ i, N (y_{i+1} - y_i))^d`.
-/

namespace KiwiLean.S0141
open Finset Matrix
open scoped RealInnerProductSpace

noncomputable section

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def gramMatrix (e : Fin d → E) : Matrix (Fin d) (Fin d) ℝ := Matrix.of (fun i j => ⟪e i, e j⟫)

def gramVolume (e : Fin d → E) : ℝ := Real.sqrt (gramMatrix e).det

def volumeE (v : Fin (d+1) → E) : ℝ :=
  gramVolume (fun c : Fin d => v (Fin.succ c) - v 0) / (d.factorial : ℝ)

theorem sqrt_mul_self_abs (a : ℝ) : Real.sqrt (a * a) = |a| := by
  rw [← sq, Real.sqrt_sq_eq_abs]

theorem gramVolume_isometry {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (φ : E →ₗᵢ[ℝ] F) (e : Fin d → E) : gramVolume (fun i => φ (e i)) = gramVolume e := by
  have h : gramMatrix (fun i => φ (e i)) = gramMatrix e := by
    ext i j
    simp [gramMatrix, φ.inner_map_map]
  rw [gramVolume, gramVolume, h]

theorem det_transpose_mul_self (M : Matrix (Fin d) (Fin d) ℝ) :
    (Mᵀ * M).det = M.det * M.det := by
  rw [Matrix.det_mul, Matrix.det_transpose]

theorem gramVolume_ofLp (x : Fin d → EuclideanSpace ℝ (Fin d)) :
    gramVolume x = |(Matrix.of fun (r : Fin d) (c : Fin d) => (x c).ofLp r).det| := by
  have h : gramMatrix x = (Matrix.of fun (r c : Fin d) => (x c).ofLp r)ᵀ
      * (Matrix.of fun (r c : Fin d) => (x c).ofLp r) := by
    ext i j
    simp only [gramMatrix, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)
  rw [gramVolume, h, det_transpose_mul_self, sqrt_mul_self_abs]

theorem volumeE_comp_isometry (φ : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] E)
    (w : Fin (d+1) → EuclideanSpace ℝ (Fin d)) :
    volumeE (fun i => φ (w i)) = simplexVolume (fun i => (w i).ofLp) := by
  have h1 : (fun c : Fin d => φ (w (Fin.succ c)) - φ (w 0))
      = fun c => φ (w (Fin.succ c) - w 0) := by
    funext c; exact (map_sub φ _ _).symm
  have hmat : (Matrix.of fun (r : Fin d) (c : Fin d) => (w (Fin.succ c) - w 0).ofLp r)
      = (Matrix.of fun (r : Fin d) (c : Fin d) => (w (Fin.succ c)).ofLp r - (w 0).ofLp r) := by
    ext r c
    simp
  rw [volumeE, h1, gramVolume_isometry, gramVolume_ofLp, hmat, simplexVolume]

theorem exists_isometry_span (u : Fin d → E) (hli : LinearIndependent ℝ u) :
    ∃ φ : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] E, ∀ c, u c ∈ Set.range φ := by
  classical
  let W : Submodule ℝ E := Submodule.span ℝ (Set.range u)
  have hfin : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite (K := ℝ) (Set.finite_range u)
  have hd : Module.finrank ℝ W = d := by
    have := finrank_span_eq_card hli
    simpa using this
  let b : OrthonormalBasis (Fin d) ℝ W := (stdOrthonormalBasis ℝ W).reindex (finCongr hd)
  let ψ : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] W := b.repr.symm
  let φ : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] E := (Submodule.subtypeₗᵢ W).comp ψ.toLinearIsometry
  refine ⟨φ, fun c => ?_⟩
  refine ⟨ψ.symm ⟨u c, Submodule.subset_span (Set.mem_range_self c)⟩, ?_⟩
  simp [φ, ψ]


/-- For a linearly independent difference family, the cyclic edges are all nonzero. -/
theorem edgeOf_ne_zero_of_linearIndependent (hd : 0 < d) (y : Fin (d+1) → E)
    (hli : LinearIndependent ℝ (fun c : Fin d => y (Fin.succ c) - y 0)) (i : Fin (d+1)) :
    edgeOf y i ≠ 0 := by
  classical
  have _ : NeZero d := ⟨Nat.pos_iff_ne_zero.mp hd⟩
  have h1 : (1 : Fin (d+1)) = Fin.succ (0 : Fin d) := by ext; simp
  intro hi
  rcases Fin.eq_zero_or_eq_succ i with h0 | ⟨c, rfl⟩
  · rw [h0] at hi
    have h := hi
    simp only [edgeOf, finRotate_apply_zero, h1] at h
    exact hli.ne_zero (0 : Fin d) h
  · by_cases hlt : (c:ℕ) + 1 < d
    · have hrot : finRotate (d+1) (Fin.succ c) = Fin.succ ⟨(c:ℕ)+1, hlt⟩ := by
        have h := finRotate_of_lt (n := d) (k := (c:ℕ)+1) hlt
        have e1 : (Fin.succ c : Fin (d+1)) = ⟨(c:ℕ)+1, by omega⟩ := rfl
        have e2 : (Fin.succ ⟨(c:ℕ)+1, hlt⟩ : Fin (d+1)) = ⟨(c:ℕ)+1+1, by omega⟩ := rfl
        rw [e1, e2]; exact h
      have hne : (⟨(c:ℕ)+1, hlt⟩ : Fin d) ≠ c := by
        intro h
        have hv : ((c:ℕ)+1) = (c:ℕ) := by
          have h2 := congrArg Fin.val h
          simp at h2
        omega
      refine hne (hli.injective ?_)
      have h := hi
      simp only [edgeOf, hrot, sub_eq_zero] at h
      show (fun c : Fin d => y (Fin.succ c) - y 0) ⟨(c:ℕ)+1, hlt⟩
        = (fun c : Fin d => y (Fin.succ c) - y 0) c
      simp only
      rw [h]
    · have hlast : (c:ℕ) + 1 = d := by have := c.isLt; omega
      have hc : (Fin.succ c : Fin (d+1)) = Fin.last d := by ext; simp [Fin.val_succ, hlast]
      have hlast2 : (⟨d - 1, by omega⟩ : Fin d) = c := by ext; simp; omega
      have h := hi
      simp only [edgeOf, hc, finRotate_last, sub_eq_zero] at h
      -- h : y 0 = y (Fin.succ c)
      have hu : (fun c : Fin d => y (Fin.succ c) - y 0) (⟨d-1, by omega⟩ : Fin d) = 0 := by
        simp only
        rw [hlast2, hc, h, sub_self]
      exact hli.ne_zero (⟨d-1, by omega⟩ : Fin d) hu

/-- The lift of `ℝ^d` coordinates into the Euclidean model space, as a linear map. -/
def toEuclid : (Fin d → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun x := WithLp.toLp 2 x
  map_add' x y := WithLp.toLp_add 2 x y
  map_smul' c x := WithLp.toLp_smul 2 c x

@[simp] theorem toEuclid_apply (x : Fin d → ℝ) : toEuclid x = WithLp.toLp 2 x := rfl

/-- **Lassak's simplex-cycle inequality in an arbitrary real inner product space.**
`K = {x | N x ≤ 1}` is a convex body with gauge `N`, `M` bounds the intrinsic `d`-volumes of
the simplices of `K`, and `y` are the cyclically ordered vertices of a nondegenerate
`d`-simplex; then `(d+1)^(d+1) vol(S)/M ≤ (∑ i, N (y_{i+1} - y_i))^d`. -/
theorem lassak_simplex_cycle_ambient
    (hd : 0 < d)
    (N : E → ℝ)
    (hN0 : N 0 = 0)
    (hNpos : ∀ x, x ≠ 0 → 0 < N x)
    (hNsmul : ∀ (t : ℝ), 0 ≤ t → ∀ x, N (t • x) = t * N x)
    (hNconv : Convex ℝ {x : E | N x ≤ 1})
    (y : Fin (d+1) → E)
    (hli : LinearIndependent ℝ (fun c : Fin d => y (Fin.succ c) - y 0))
    (M : ℝ) (hMpos : 0 < M)
    (hM : ∀ z : Fin (d+1) → E, (∀ i, N (z i) ≤ 1) → volumeE z ≤ M) :
    ((d:ℝ)+1) ^ (d+1) * volumeE y / M ≤ (∑ i, N (edgeOf y i)) ^ d := by
  classical
  have _ : NeZero d := ⟨Nat.pos_iff_ne_zero.mp hd⟩
  obtain ⟨φ, hφ⟩ := exists_isometry_span (fun c : Fin d => y (Fin.succ c) - y 0) hli
  -- preimages of the translated vertices
  set w : Fin (d+1) → EuclideanSpace ℝ (Fin d) :=
    Fin.cases 0 (fun c => Classical.choose (hφ c)) with hwdef
  have hw : ∀ i, φ (w i) = y i - y 0 := by
    intro i
    rcases Fin.eq_zero_or_eq_succ i with h | ⟨c, rfl⟩
    · subst h
      simp [hwdef]
    · simp only [hwdef, Fin.cases_succ]
      exact Classical.choose_spec (hφ c)
  -- the Euclidean model family and the transferred gauge
  set v : Fin (d+1) → (Fin d → ℝ) := fun i => (w i).ofLp with hvdef
  set N' : (Fin d → ℝ) → ℝ := fun x => N (φ (toEuclid x)) with hN'def
  have hN'0 : N' 0 = 0 := by
    simp only [hN'def, toEuclid_apply, WithLp.toLp_zero, map_zero]
    exact hN0
  have hN'pos : ∀ x, x ≠ 0 → 0 < N' x := by
    intro x hx
    refine hNpos _ ?_
    intro hcon
    apply hx
    have h2 : toEuclid x = 0 := φ.injective (by rw [hcon, map_zero])
    simpa [toEuclid_apply] using congrArg WithLp.ofLp h2
  have hN'smul : ∀ (t : ℝ), 0 ≤ t → ∀ x, N' (t • x) = t * N' x := by
    intro t ht x
    simp only [hN'def, toEuclid_apply, WithLp.toLp_smul, map_smul]
    exact hNsmul t ht _
  have hN'conv : Convex ℝ {x : Fin d → ℝ | N' x ≤ 1} := by
    have hL : Convex ℝ (toEuclid ⁻¹' (φ ⁻¹' {z : E | N z ≤ 1})) :=
      hNconv.linear_preimage (φ.toLinearMap.comp toEuclid)
    have hset : {x : Fin d → ℝ | N' x ≤ 1}
        = toEuclid ⁻¹' (φ ⁻¹' {z : E | N z ≤ 1}) := by
      ext x
      simp [hN'def]
    rw [hset]
    exact hL
  -- the volumes agree
  have hfe : (fun i => φ (w i)) = fun i => y i - y 0 := by
    funext i
    exact hw i
  have htrans : volumeE (fun i => y i - y 0) = volumeE y := by
    simp [volumeE]
  have hsv : simplexVolume v = volumeE y := by
    rw [hvdef, ← volumeE_comp_isometry φ w, hfe, htrans]
  -- the gauges of the cyclic edges agree
  have hedge : ∀ i, N' (edgeOf v i) = N (edgeOf y i) := by
    intro i
    have hφedge : φ (toEuclid (edgeOf v i)) = edgeOf y i := by
      have h1 : toEuclid (edgeOf v i) = edgeOf (fun j => toEuclid (v j)) i := by
        simp only [edgeOf, map_sub]
      rw [h1]
      have h2 : φ (edgeOf (fun j => toEuclid (v j)) i)
          = edgeOf (fun j => φ (toEuclid (v j))) i := by
        simp only [edgeOf, map_sub]
      rw [h2]
      have h3 : (fun j => φ (toEuclid (v j))) = fun j => y j - y 0 := by
        funext j
        have hvj : toEuclid (v j) = w j := by
          rw [hvdef]
          simp [toEuclid_apply]
        rw [hvj]
        exact hw j
      rw [h3]
      simp only [edgeOf]
      abel
    simp only [hN'def]
    rw [hφedge]
  have hpos' : ∀ i, 0 < N' (edgeOf v i) := by
    intro i
    rw [hedge i]
    exact hNpos _ (edgeOf_ne_zero_of_linearIndependent hd y hli i)
  -- the volume bound on the model
  have hnd' : ∀ z : Fin (d+1) → (Fin d → ℝ), (∀ i, N' (z i) ≤ 1) → simplexVolume z ≤ M := by
    intro z hz
    have hz' : ∀ i, N (φ (toEuclid (z i))) ≤ 1 := by
      intro i; exact hz i
    have h1 := hM (fun i => φ (toEuclid (z i))) hz'
    have h2 : volumeE (fun i => φ (toEuclid (z i)))
        = simplexVolume (fun i => (toEuclid (z i)).ofLp) :=
      volumeE_comp_isometry φ (fun i => toEuclid (z i))
    have h3 : (fun i => (toEuclid (z i)).ofLp) = z := by
      funext i; simp
    rw [h2, h3] at h1
    exact h1
  -- apply the Euclidean theorem
  have hmain := lassak_simplex_cycle_pos hd N' hN'0 hN'pos hN'smul hN'conv v hpos' M hMpos hnd'
  rw [hsv] at hmain
  have hsum : (∑ i, N' (edgeOf v i)) = ∑ i, N (edgeOf y i) :=
    Finset.sum_congr rfl (fun i _ => hedge i)
  rwa [hsum] at hmain

/-- The root form of Lassak's inequality in an arbitrary ambient inner product space. -/
theorem lassak_simplex_cycle_ambient_rpow
    (hd : 0 < d)
    (N : E → ℝ)
    (hN0 : N 0 = 0)
    (hNpos : ∀ x, x ≠ 0 → 0 < N x)
    (hNsmul : ∀ (t : ℝ), 0 ≤ t → ∀ x, N (t • x) = t * N x)
    (hNconv : Convex ℝ {x : E | N x ≤ 1})
    (y : Fin (d+1) → E)
    (hli : LinearIndependent ℝ (fun c : Fin d => y (Fin.succ c) - y 0))
    (M : ℝ) (hMpos : 0 < M)
    (hM : ∀ z : Fin (d+1) → E, (∀ i, N (z i) ≤ 1) → volumeE z ≤ M) :
    ((((d:ℝ)+1) ^ (d+1) * volumeE y / M) ^ ((d:ℝ)⁻¹)) ≤
      ∑ i, N (edgeOf y i) := by
  classical
  have hmain := lassak_simplex_cycle_ambient hd N hN0 hNpos hNsmul hNconv y hli M hMpos hM
  have hL : 0 < ∑ i, N (edgeOf y i) :=
    Finset.sum_pos (fun i _ => hNpos _ (edgeOf_ne_zero_of_linearIndependent hd y hli i))
      ⟨0, Finset.mem_univ 0⟩
  have hvol : 0 ≤ volumeE y := by
    unfold volumeE gramVolume
    positivity
  have hC : 0 ≤ ((d:ℝ)+1) ^ (d+1) * volumeE y / M := by positivity
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [Real.rpow_inv_le_iff_of_pos hC hL.le hdR, Real.rpow_natCast]
  exact hmain

end
end KiwiLean.S0141

#print axioms KiwiLean.S0141.lassak_simplex_cycle_ambient
#print axioms KiwiLean.S0141.lassak_simplex_cycle_ambient_rpow
#print axioms KiwiLean.S0141.edgeOf_ne_zero_of_linearIndependent
#print axioms KiwiLean.S0141.volumeE_comp_isometry
