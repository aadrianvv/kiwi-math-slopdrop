import KiwiLean.S0004.GreenDeterminant
import KiwiLean.S0004.ChainGeometry

/-! S0004: identify the Green parametrization with the actual polygonal
concave-chain polytope, not just an abstract family of matrix images. -/
namespace KiwiLean.S0004

open MeasureTheory Set Filter Matrix
open scoped BigOperators Topology

/-- Undivided slope drop at a node. -/
def dropNumer (L M R yl ym yr : ℝ) : ℝ :=
  (R-L)*ym - (R-M)*yl - (M-L)*yr

/-- A tent centered at a node has exactly one nonzero slope drop. -/
lemma dropNumer_green (a b L M R c : ℝ) (hba : a < b) (hLM : L < M) (hMR : M < R)
    (hc : c ≤ L ∨ c = M ∨ R ≤ c) :
    dropNumer L M R (chainGreen a b L c) (chainGreen a b M c) (chainGreen a b R c) =
      if c=M then (R-M)*(M-L) else 0 := by
  rcases hc with h | rfl | h
  · have hlm := h.trans_lt hLM
    have hlr := hlm.trans hMR
    simp only [dropNumer,chainGreen,min_eq_right h,max_eq_left h,
      min_eq_right hlm.le,max_eq_left hlm.le,min_eq_right hlr.le,max_eq_left hlr.le,
      ite_eq_right hlm.ne]
    ring
  · have hba' := (sub_pos.mpr hba).ne'
    simp [dropNumer,chainGreen,min_eq_left hLM.le,max_eq_right hLM.le,
      min_eq_right hMR.le,max_eq_left hMR.le]
    field_simp
    ring
  · have hcm := hMR.trans_le h
    have hcl := hLM.trans hcm
    simp only [dropNumer,chainGreen,min_eq_left hcl.le,max_eq_right hcl.le,
      min_eq_left hcm.le,max_eq_right hcm.le,min_eq_left h,max_eq_right h,
      ite_eq_right hcm.ne']
    ring

variable {m : ℕ}

/-- Green potential evaluated at any of the two ends or interior sites. -/
noncomputable def tentOrd (x : ℕ → ℝ) (d : Fin m → ℝ) (r : ℕ) : ℝ :=
  ∑ j : Fin m, chainGreen (x 0) (x (m+1)) (x r) (x (j.val+1))*d j

noncomputable def interiorGreen (m : ℕ) (x : ℕ → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  siteGreen m (x 0) (x (m+1)) (fun j => x (j+1))

lemma interiorGreen_apply (x : ℕ → ℝ) (d : Fin m → ℝ) (i : Fin m) :
    ((interiorGreen m x).toLin' d) i = tentOrd x d (i.val+1) := rfl

lemma tentOrd_left (x : ℕ → ℝ) (hx : StrictMono x) (d : Fin m → ℝ) : tentOrd x d 0 = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  have H := hx.monotone (show 0 ≤ j.val+1 by omega)
  simp [chainGreen,min_eq_left H]

lemma tentOrd_right (x : ℕ → ℝ) (hx : StrictMono x) (d : Fin m → ℝ) : tentOrd x d (m+1) = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  have H := hx.monotone (show j.val+1 ≤ m+1 by omega)
  simp [chainGreen,max_eq_left H]

lemma prevHeight_green (x : ℕ → ℝ) (hx : StrictMono x) (d : Fin m → ℝ) (i : Fin m) :
    prevHeight ((interiorGreen m x).toLin' d) i = tentOrd x d i.val := by
  unfold prevHeight
  split
  next hi =>
    rw [interiorGreen_apply]
    have H : i.val-1+1=i.val := by omega
    exact congrArg (tentOrd x d) H
  next hi =>
    have H : i.val=0 := by omega
    rw [H,tentOrd_left x hx d]

lemma nextHeight_green (x : ℕ → ℝ) (hx : StrictMono x) (d : Fin m → ℝ) (i : Fin m) :
    nextHeight ((interiorGreen m x).toLin' d) i = tentOrd x d (i.val+2) := by
  unfold nextHeight
  split
  next hi => rfl
  next hi =>
    have H : i.val+2=m+1 := by omega
    rw [H,tentOrd_right x hx d]

/-- The discrete Dirichlet second difference inverts the Green matrix
with a strictly positive diagonal coefficient at every node. -/
lemma tentOrd_dropNumer (x : ℕ → ℝ) (hx : StrictMono x) (d : Fin m → ℝ) (i : Fin m) :
    dropNumer (x i.val) (x (i.val+1)) (x (i.val+2))
      (tentOrd x d i.val) (tentOrd x d (i.val+1)) (tentOrd x d (i.val+2)) =
       (x (i.val+2)-x (i.val+1))*(x (i.val+1)-x i.val)*d i := by
  let L := x i.val
  let M := x (i.val+1)
  let R := x (i.val+2)
  have hLM : L < M := hx (by omega)
  have hMR : M < R := hx (by omega)
  have hba : x 0 < x (m+1) := hx (by omega)
  let g := fun t (j : Fin m) => chainGreen (x 0) (x (m+1)) t (x (j.val+1))
  have hg (j : Fin m) : dropNumer L M R (g L j) (g M j) (g R j) =
      if j=i then (R-M)*(M-L) else 0 := by
    have heq : x (j.val+1)=M ↔ j=i := by
      dsimp [M]
      rw [hx.injective.eq_iff, Nat.add_right_cancel_iff]
      exact Fin.ext_iff.symm
    have hc : x (j.val+1) ≤ L ∨ x (j.val+1) = M ∨ R ≤ x (j.val+1) := by
      rcases lt_trichotomy j i with hj | rfl | hj
      · exact Or.inl (hx.monotone (show j.val+1 ≤ i.val by omega))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (hx.monotone (show i.val+2 ≤ j.val+1 by omega)))
    simpa [g,heq] using dropNumer_green (x 0) (x (m+1)) L M R (x (j.val+1)) hba hLM hMR hc
  change dropNumer L M R (∑ j, g L j*d j) (∑ j, g M j*d j) (∑ j, g R j*d j) =
    (R-M)*(M-L)*d i
  calc
    _ = ∑ j, dropNumer L M R (g L j) (g M j) (g R j) * d j := by
      simp only [dropNumer,Finset.mul_sum,Finset.sum_sub_distrib,sub_mul,mul_assoc]
    _ = _ := by simp [hg,ite_mul]

lemma concave_green_iff (x : ℕ → ℝ) (hx : StrictMono x) (d : Fin m → ℝ) :
    ConcaveChain x ((interiorGreen m x).toLin' d) ↔ ∀ i, 0 ≤ d i := by
  unfold ConcaveChain
  apply forall_congr'
  intro i
  rw [prevHeight_green x hx,nextHeight_green x hx,interiorGreen_apply]
  have H := tentOrd_dropNumer x hx d i
  have hR : 0 < x (i.val+2)-x (i.val+1) := sub_pos.mpr (hx (by omega))
  have hL : 0 < x (i.val+1)-x i.val := sub_pos.mpr (hx (by omega))
  have hiff := mul_nonneg_iff_of_pos_left (b := d i) (mul_pos hR hL)
  dsimp only [dropNumer] at H
  constructor
  · intro h
    apply hiff.mp
    linarith
  · intro h
    have H' := hiff.mpr h
    linarith

lemma interiorGreen_nonneg (x : ℕ → ℝ) (hx : StrictMono x) (i j : Fin m) :
    0 ≤ interiorGreen m x i j := by
  change 0 ≤ (min (x (i.val+1)) (x (j.val+1)) - x 0) *
    (x (m+1) - max (x (i.val+1)) (x (j.val+1))) / (x (m+1) - x 0)
  apply div_nonneg
  · apply mul_nonneg
    · exact sub_nonneg.mpr (le_min (hx.monotone (by omega)) (hx.monotone (by omega)))
    · exact sub_nonneg.mpr (max_le (hx.monotone (by omega)) (hx.monotone (by omega)))
  · exact sub_nonneg.mpr (hx.monotone (by omega))

theorem greenHeightSet_eq_polygonalPoly (n : ℕ) (x : ℕ → ℝ) (hx : StrictMono x)
    (U : Fin (n+1) → ℝ) :
    greenHeightSet (n+1) (x 0) (x (n+2)) (fun j => x (j+1)) U = PolygonalPoly x U := by
  let G := interiorGreen (n+1) x
  have Hdet : G.det ≠ 0 := by
    change (siteGreen (n+1) _ _ _).det ≠ 0
    rw [siteGreen_det n _ _ _ (fun i j hij => hx.monotone (by omega)) (hx (by omega)) (hx (by omega))]
    apply ne_of_gt
    have h₀ : 0 < x (0+1) - x 0 := sub_pos.mpr (hx (by omega))
    have hend : 0 < x (n+2)-x (n+1) := sub_pos.mpr (hx (by omega))
    have htotal : 0 < x (n+2)-x 0 := sub_pos.mpr (hx (by omega))
    have hp : 0 < ∏ j ∈ Finset.range n, (x (j+1+1) - x (j+1)) :=
      Finset.prod_pos fun i _ => sub_pos.mpr (hx (by omega))
    exact div_pos (mul_pos (mul_pos h₀ hp) hend) htotal
  have hsur : Function.Surjective G.toLin' :=
    (G.toLin'.equivOfDetNeZero (by rwa [LinearMap.det_toLin'])).surjective
  ext y
  constructor
  · rintro ⟨d,hd,rfl⟩
    change (∀ i, 0 ≤ G.toLin' d i ∧ G.toLin' d i ≤ U i) ∧ ConcaveChain x (G.toLin' d)
    refine ⟨fun i => ⟨?_, hd.2 i⟩, (concave_green_iff x hx d).mpr hd.1⟩
    change 0 ≤ ∑ j : Fin (n+1), interiorGreen (n+1) x i j * d j
    exact Finset.sum_nonneg (fun j _ => mul_nonneg (interiorGreen_nonneg x hx i j) (hd.1 j))
  · intro hy
    obtain ⟨d,rfl⟩ := hsur y
    refine ⟨d, ⟨(concave_green_iff x hx d).mp hy.2, fun i => (hy.1 i).2⟩,rfl⟩

end KiwiLean.S0004
