import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
import Mathlib.Tactic

open Finset Matrix
open scoped BigOperators

namespace KiwiLean.Wave4_5

def BaryMatrix {d : ℕ} {V : Type*} (p : V → Fin (d+1) → ℝ)
    (w : Fin (d+1) → V) : Matrix (Fin (d+1)) (Fin (d+1)) ℝ :=
  fun i j => p (w j) i

def Facet {d : ℕ} {V : Type*} (w : Fin (d+1) → V) (j : Fin (d+1)) :
    Fin d → V := w ∘ j.succAbove

def down {d : ℕ} {V : Type*} (p : V → Fin (d+2) → ℝ) :
    V → Fin (d+1) → ℝ := fun v i => p v i.succ

/-- Barycentric signed volume is the signed sum of the cones from the first simplex vertex. -/
theorem bary_det_boundary {d : ℕ} {V : Type*} (p : V → Fin (d+2) → ℝ)
    (w : Fin (d+2) → V) (hs : ∀ j, ∑ i, p (w j) i = 1) :
    (BaryMatrix p w).det =
      ∑ j : Fin (d+2), (-1 : ℝ)^(j : ℕ) * (BaryMatrix (down p) (Facet w j)).det := by
  let A := BaryMatrix p w
  have H := Matrix.det_updateRow_sum A 0 (fun _ => (1 : ℝ))
  have hs' : (∑ i : Fin (d+2), (1 : ℝ) • A i) = fun _ => 1 := by
    funext j
    simp only [one_smul]
    change (∑ i : Fin (d+2), (fun k : Fin (d+2) => A i k)) j = 1
    rw [Fintype.sum_apply]
    exact hs j
  rw [hs',one_smul] at H
  rw [← H, Matrix.det_succ_row_zero]
  apply Finset.sum_congr rfl
  intro j _
  have HE : (A.updateRow 0 (fun _ => 1)).submatrix Fin.succ j.succAbove =
      BaryMatrix (down p) (Facet w j) := by
    ext i k
    simp [Matrix.submatrix_apply,Matrix.updateRow_apply,BaryMatrix,down,Facet,A]
  rw [HE]
  simp [Matrix.updateRow_apply]

structure OrientChain (d : ℕ) (V : Type*) where
  cells : Finset (Fin (d+1) → V)
  multiplicity : (Fin (d+1) → V) → ℝ

noncomputable def chainEval {d : ℕ} {V : Type*} (c : OrientChain d V)
    (f : (Fin (d+1) → V) → ℝ) : ℝ :=
  ∑ w ∈ c.cells, c.multiplicity w * f w

noncomputable def boundaryEval {d : ℕ} {V : Type*} (c : OrientChain (d+1) V)
    (f : (Fin (d+1) → V) → ℝ) : ℝ :=
  chainEval c (fun w => ∑ j : Fin (d+2), (-1 : ℝ)^(j : ℕ) * f (Facet w j))

def Active {d : ℕ} {V : Type*} (c : OrientChain d V) (v : V) : Prop :=
  ∃ w ∈ c.cells, ∃ i, w i = v

def offFace {d : ℕ} {V : Type*} (p : V → Fin (d+2) → ℝ)
    (f : Fin (d+1) → V) : Prop :=
  ∃ j : Fin (d+1), ∀ i, p (f i) j.succ = 0

/-- A signed facet ledger recursively records cancellation of interior facets.
Only opposite-facet faces survive; faces lying in any other outer facet
may be ignored by cochains that vanish there. -/
inductive FacetLedger {V : Type*} : ∀ d, OrientChain d V → (V → Fin (d+1) → ℝ) → Prop
  | zero {c : OrientChain 0 V} {p} :
      chainEval c (fun _ => 1) = 1 → FacetLedger 0 c p
  | succ {d : ℕ} {c : OrientChain (d+1) V} {p} (child : OrientChain d V) :
      (∀ v, Active child v → Active c v ∧ p v 0 = 0) →
      (∀ f, (∀ a, offFace p a → f a = 0) → boundaryEval c f = chainEval child f) →
      FacetLedger d child (down p) →
      FacetLedger (d+1) c p

theorem down_col_sum {d : ℕ} {V : Type*} (p : V → Fin (d+2) → ℝ) (v : V)
    (hs : ∑ j, p v j = 1) (h0 : p v 0 = 0) : ∑ j, down p v j = 1 := by
  rw [Fin.sum_univ_succ, h0, zero_add] at hs
  exact hs

theorem ledger_det_mass {V : Type*} {d : ℕ} {c : OrientChain d V}
    {p : V → Fin (d+1) → ℝ} (L : FacetLedger d c p)
    (q : V → Fin (d+1) → ℝ)
    (hs : ∀ v, Active c v → ∑ i, q v i = 1)
    (hz : ∀ v i, p v i = 0 → q v i = 0) :
    chainEval c (fun w => (BaryMatrix q w).det) = 1 := by
  induction L with
  | zero hc =>
    rw [← hc]
    unfold chainEval
    apply Finset.sum_congr rfl
    intro w hw
    have H := hs (w 0) ⟨w,hw,0,rfl⟩
    rw [Fin.sum_univ_one] at H
    dsimp only
    rw [Matrix.det_fin_one,BaryMatrix,H]
  | @succ d c p child hActive hBoundary L ih =>
    have Hc : chainEval c (fun w => (BaryMatrix q w).det) =
        boundaryEval c (fun a => (BaryMatrix (down q) a).det) := by
      unfold boundaryEval chainEval
      apply Finset.sum_congr rfl
      intro w hw
      dsimp only
      rw [bary_det_boundary q w (fun j => hs (w j) ⟨w,hw,j,rfl⟩)]
    rw [Hc, hBoundary]
    · apply ih
      · intro v hv
        obtain ⟨ha,h0⟩ := hActive v hv
        exact down_col_sum q v (hs v ha) (hz v 0 h0)
      · intro v j hj
        exact hz v j.succ hj
    · intro a ha
      obtain ⟨j,hj⟩ := ha
      exact Matrix.det_eq_zero_of_row_eq_zero j (fun i => hz (a i) j.succ (hj i))

end KiwiLean.Wave4_5


namespace KiwiLean.Wave4_5

def AnchorShear (d : ℕ) : Matrix (Fin (d+1)) (Fin (d+1)) ℝ :=
  fun i j => if i = j then 1 else if i = 0 then -1 else 0

theorem anchorShear_det (d : ℕ) : (AnchorShear d).det = 1 := by
  have H : (AnchorShear d).IsUpperTriangular := by
    intro i j h
    have hij : i ≠ j := ne_of_gt h
    have hi0 : i ≠ 0 := Fin.ne_of_gt ((Fin.zero_le j).trans_lt h)
    simp [AnchorShear,hij,hi0]
  rw [Matrix.det_of_isUpperTriangular H]
  simp [AnchorShear]

theorem anchor_mul_zero {d : ℕ} (A : Matrix (Fin (d+1)) (Fin (d+1)) ℝ) (i : Fin (d+1)) :
    (A * AnchorShear d) i 0 = A i 0 := by
  rw [Matrix.mul_apply,Fin.sum_univ_succ]
  simp [AnchorShear,Fin.succ_ne_zero]

theorem anchor_mul_succ {d : ℕ} (A : Matrix (Fin (d+1)) (Fin (d+1)) ℝ)
    (i : Fin (d+1)) (j : Fin d) :
    (A * AnchorShear d) i j.succ = A i j.succ - A i 0 := by
  rw [Matrix.mul_apply,Fin.sum_univ_succ]
  have H : (∑ k : Fin d, A i k.succ * AnchorShear d k.succ j.succ) = A i j.succ := by
    rw [Finset.sum_eq_single j]
    · simp [AnchorShear]
    · intro k _ h
      simp [AnchorShear,h,Fin.succ_ne_zero]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  rw [H]
  simp [AnchorShear,(Fin.succ_ne_zero j).symm]
  ring

/-- Barycentric determinants agree exactly with affine determinants in the
coordinates obtained by deleting the first barycentric coordinate. -/
theorem affine_det_eq {d : ℕ} (A : Matrix (Fin (d+1)) (Fin (d+1)) ℝ)
    (hs : ∀ j, ∑ i, A i j = 1) :
    A.det = (Matrix.of (fun i j : Fin d => A i.succ j.succ - A i.succ 0)).det := by
  let B := A * AnchorShear d
  have hB (j : Fin (d+1)) (hj : j ≠ 0) : ∑ i, B i j = 0 := by
    obtain ⟨k,rfl⟩ := Fin.exists_succ_eq.mpr hj
    simp only [B,anchor_mul_succ,Finset.sum_sub_distrib,hs,sub_self]
  have hsum : ∑ i, B i 0 = 1 := by simp only [B,anchor_mul_zero,hs]
  calc
    _ = B.det := by simp [B,Matrix.det_mul,anchorShear_det]
    _ = _ := by
      rw [Matrix.det_eq_sum_column_mul_submatrix_succAbove_succAbove_det B 0 0 hB,hsum]
      have hM : B.submatrix (Fin.succAbove 0) (Fin.succAbove 0) =
          Matrix.of (fun i j : Fin d => A i.succ j.succ - A i.succ 0) := by
        ext i j
        simp [Matrix.submatrix_apply,Fin.succAbove_zero,B,anchor_mul_succ]
      rw [hM]
      simp

end KiwiLean.Wave4_5


namespace KiwiLean.Wave4_5

def facetOf {d : ℕ} {V : Type*} (e : (Fin (d+2) → V) × Fin (d+2)) :
    Fin (d+1) → V := Facet e.1 e.2

noncomputable def incidencePairs {d : ℕ} {V : Type*} (c : OrientChain (d+1) V) :
    Finset ((Fin (d+2) → V) × Fin (d+2)) :=
  c.cells ×ˢ Finset.univ

noncomputable def boundaryCoefficient {d : ℕ} {V : Type*} (c : OrientChain (d+1) V)
    (a : Fin (d+1) → V) : ℝ := by
  classical
  exact ∑ e ∈ (incidencePairs c).filter (fun e => facetOf e = a),
    c.multiplicity e.1 * (-1 : ℝ)^(e.2 : ℕ)

noncomputable def chainCoefficient {d : ℕ} {V : Type*} (c : OrientChain d V)
    (a : Fin (d+1) → V) : ℝ := by
  classical
  exact if a ∈ c.cells then c.multiplicity a else 0

theorem boundaryEval_by_coefficients {d : ℕ} {V : Type*} (c : OrientChain (d+1) V)
    (U : Finset (Fin (d+1) → V)) (hU : ∀ a ∈ incidencePairs c, facetOf a ∈ U)
    (f : (Fin (d+1) → V) → ℝ) :
    boundaryEval c f = ∑ a ∈ U, boundaryCoefficient c a * f a := by
  classical
  unfold boundaryEval chainEval
  simp_rw [Finset.mul_sum, ← mul_assoc]
  have H := Finset.sum_product c.cells (Finset.univ : Finset (Fin (d+2)))
    (fun e => (c.multiplicity e.1 * (-1 : ℝ)^(e.2 : ℕ)) * f (facetOf e))
  unfold facetOf at H
  rw [← H]
  change ∑ e ∈ incidencePairs c, (c.multiplicity e.1 * (-1 : ℝ)^(e.2 : ℕ)) * f (facetOf e) = _
  rw [← Finset.sum_fiberwise_of_maps_to hU]
  apply Finset.sum_congr rfl
  intro a _
  unfold boundaryCoefficient
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e he
  rw [(Finset.mem_filter.mp he).2]

theorem chainEval_by_coefficients {d : ℕ} {V : Type*} (c : OrientChain d V)
    (U : Finset (Fin (d+1) → V)) (hU : c.cells ⊆ U)
    (f : (Fin (d+1) → V) → ℝ) :
    chainEval c f = ∑ a ∈ U, chainCoefficient c a * f a := by
  classical
  unfold chainEval chainCoefficient
  have H (a : Fin (d+1) → V) : (if a ∈ c.cells then c.multiplicity a else 0) * f a =
      if a ∈ c.cells then c.multiplicity a * f a else 0 := by split_ifs <;> simp
  simp_rw [H,← Finset.sum_filter]
  congr 1
  ext a
  exact ⟨fun ha => Finset.mem_filter.mpr ⟨hU ha,ha⟩,fun ha => (Finset.mem_filter.mp ha).2⟩

theorem facetLedger_of_face_coefficients {d : ℕ} {V : Type*} (c : OrientChain (d+1) V)
    (p : V → Fin (d+2) → ℝ) (child : OrientChain d V)
    (hActive : ∀ v, Active child v → Active c v ∧ p v 0 = 0)
    (hCoeffs : ∀ a, ¬ offFace p a → boundaryCoefficient c a = chainCoefficient child a)
    (hChild : FacetLedger d child (down p)) : FacetLedger (d+1) c p := by
  classical
  apply FacetLedger.succ child hActive _ hChild
  intro f hf
  let U := (incidencePairs c).image facetOf ∪ child.cells
  rw [boundaryEval_by_coefficients c U (fun e he => Finset.mem_union.mpr
      (Or.inl (Finset.mem_image_of_mem facetOf he))),
    chainEval_by_coefficients child U Finset.subset_union_right]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : offFace p a
  · rw [hf a ha, mul_zero,mul_zero]
  · rw [hCoeffs a ha]

end KiwiLean.Wave4_5


namespace KiwiLean.Wave4_5

/-- Sign of the normalized orientation of a nondegenerate ordered cell. -/
noncomputable def orientationWeight (x : ℝ) : ℝ :=
  if 0 < x then 1 else -1

theorem orientationWeight_neg {x : ℝ} (hx : x ≠ 0) :
    orientationWeight (-x) = -orientationWeight x := by
  unfold orientationWeight
  rcases lt_or_gt_of_ne hx with h | h <;> simp [h, not_lt_of_ge h.le]

def coned {d : ℕ} {V : Type*} (w : Fin (d+2) → V) (j : Fin (d+2)) :
    Fin (d+2) → V := Fin.cons (w j) (Facet w j)

theorem coned_det {d : ℕ} {V : Type*} (p : V → Fin (d+2) → ℝ)
    (w : Fin (d+2) → V) (j : Fin (d+2)) :
    (BaryMatrix p (coned w j)).det = (-1 : ℝ)^(j : ℕ) * (BaryMatrix p w).det := by
  have H : BaryMatrix p (coned w j) =
      (BaryMatrix p w).submatrix id j.cycleRange.symm := by
    ext i k
    refine Fin.cases ?_ (fun a => ?_) k
    · simp [BaryMatrix,coned,Matrix.submatrix_apply]
    · simp [BaryMatrix,coned,Facet,Matrix.submatrix_apply]
  rw [H, Matrix.det_permute']
  simp [Fin.sign_cycleRange]

theorem oriented_incidence_eq_cone_sign {d : ℕ} {V : Type*} (p : V → Fin (d+2) → ℝ)
    (w : Fin (d+2) → V) (j : Fin (d+2)) (h : (BaryMatrix p w).det ≠ 0) :
    orientationWeight ((BaryMatrix p w).det) * (-1 : ℝ)^(j : ℕ) =
      orientationWeight ((BaryMatrix p (coned w j)).det) := by
  rw [coned_det]
  rcases neg_one_pow_eq_or ℝ (j : ℕ) with hj | hj
  · rw [hj,mul_one,one_mul]
  · rw [hj,mul_neg_one,neg_one_mul,orientationWeight_neg h]

/-- Two nondegenerate incidences lying on opposite sides in determinant
coordinates have cancelling oriented boundary coefficients. -/
theorem oriented_interior_pair_cancel {d : ℕ} {V : Type*} (p : V → Fin (d+2) → ℝ)
    (w z : Fin (d+2) → V) (i j : Fin (d+2))
    (hw : (BaryMatrix p w).det ≠ 0) (hz : (BaryMatrix p z).det ≠ 0)
    (hi : 0 < (BaryMatrix p (coned w i)).det)
    (hj : (BaryMatrix p (coned z j)).det < 0) :
    orientationWeight ((BaryMatrix p w).det) * (-1 : ℝ)^(i : ℕ) +
      orientationWeight ((BaryMatrix p z).det) * (-1 : ℝ)^(j : ℕ) = 0 := by
  rw [oriented_incidence_eq_cone_sign p w i hw,oriented_incidence_eq_cone_sign p z j hz]
  simp [orientationWeight,hi,not_lt_of_ge hj.le]

end KiwiLean.Wave4_5


namespace KiwiLean.Wave4_5

/-- On the opposite outer facet, a positive apex height preserves the
facet's own normalized orientation. -/
theorem oriented_boundary_incidence {d : ℕ} {V : Type*} (p : V → Fin (d+2) → ℝ)
    (w : Fin (d+2) → V) (j : Fin (d+2))
    (hw : (BaryMatrix p w).det ≠ 0) (h0 : 0 < p (w j) 0)
    (hf : ∀ i, p (Facet w j i) 0 = 0) :
    orientationWeight ((BaryMatrix p w).det) * (-1 : ℝ)^(j : ℕ) =
      orientationWeight ((BaryMatrix (down p) (Facet w j)).det) := by
  rw [oriented_incidence_eq_cone_sign p w j hw]
  let A := BaryMatrix p (coned w j)
  have HE : A.det = p (w j) 0 * (BaryMatrix (down p) (Facet w j)).det := by
    rw [Matrix.det_succ_row_zero,Fin.sum_univ_succ]
    have Hzero : (∑ i : Fin (d+1), (-1 : ℝ)^(i.succ : ℕ) * A 0 i.succ *
      (A.submatrix Fin.succ i.succ.succAbove).det) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      simp [A,BaryMatrix,coned,hf]
    rw [Hzero,add_zero]
    have Hsub : A.submatrix Fin.succ (Fin.succAbove 0) = BaryMatrix (down p) (Facet w j) := by
      ext i k
      simp [Matrix.submatrix_apply,A,BaryMatrix,coned,down]
    rw [Hsub]
    simp [A,BaryMatrix,coned]
  rw [show (BaryMatrix p (coned w j)).det = A.det by rfl, HE]
  simp [orientationWeight, mul_pos_iff_of_pos_left h0]

noncomputable def orientedChain {d : ℕ} {V : Type*} (S : Finset (Fin (d+1) → V))
    (p : V → Fin (d+1) → ℝ) : OrientChain d V :=
  ⟨S, fun w => orientationWeight ((BaryMatrix p w).det)⟩

theorem orientedChain_weight {d : ℕ} {V : Type*} (S : Finset (Fin (d+1) → V))
    (p : V → Fin (d+1) → ℝ) (w : Fin (d+1) → V) :
    |(orientedChain S p).multiplicity w| ≤ 1 := by
  change |orientationWeight ((BaryMatrix p w).det)| ≤ 1
  unfold orientationWeight
  split_ifs <;> norm_num

end KiwiLean.Wave4_5


namespace KiwiLean.Wave4_5

noncomputable def facetIncidences {d : ℕ} {V : Type*} (c : OrientChain (d+1) V)
    (a : Fin (d+1) → V) : Finset ((Fin (d+2) → V) × Fin (d+2)) := by
  classical
  exact (incidencePairs c).filter (fun e => facetOf e = a)

/-- The three local possibilities in a face-to-face subdivision. Faces
ignored by the cone (those in other outer facets) need not be classified. -/
noncomputable def LocalFacetIncidence {d : ℕ} {V : Type*}
    (S : Finset (Fin (d+2) → V)) (p : V → Fin (d+2) → ℝ)
    (T : Finset (Fin (d+1) → V)) (a : Fin (d+1) → V) : Prop := by
  classical
  let I := facetIncidences (orientedChain S p) a
  exact (I = ∅ ∧ a ∉ T) ∨
    (∃ e f, e ≠ f ∧ I = {e,f} ∧ a ∉ T ∧
      0 < (BaryMatrix p (coned e.1 e.2)).det ∧
      (BaryMatrix p (coned f.1 f.2)).det < 0) ∨
    (∃ e, I = {e} ∧ a ∈ T ∧ 0 < p (e.1 e.2) 0 ∧ ∀ j, p (a j) 0 = 0)

theorem oriented_incidence_coefficients {d : ℕ} {V : Type*}
    (S : Finset (Fin (d+2) → V)) (p : V → Fin (d+2) → ℝ)
    (T : Finset (Fin (d+1) → V)) (a : Fin (d+1) → V)
    (hn : ∀ w ∈ S, (BaryMatrix p w).det ≠ 0) (h : LocalFacetIncidence S p T a) :
    boundaryCoefficient (orientedChain S p) a =
      chainCoefficient (orientedChain T (down p)) a := by
  classical
  unfold LocalFacetIncidence at h
  dsimp only at h
  change (∑ e ∈ facetIncidences (orientedChain S p) a,
    orientationWeight ((BaryMatrix p e.1).det) * (-1 : ℝ)^(e.2 : ℕ)) =
    (if a ∈ T then orientationWeight ((BaryMatrix (down p) a).det) else 0)
  have HI (e) (he : e ∈ facetIncidences (orientedChain S p) a) :
      e.1 ∈ S ∧ Facet e.1 e.2 = a := by
    obtain ⟨hl,hr⟩ := Finset.mem_filter.mp he
    exact ⟨(Finset.mem_product.mp hl).1,hr⟩
  rcases h with ⟨hI,hT⟩ | ⟨e,f,hef,hI,hT,hp,hm⟩ | ⟨e,hI,hT,hp,ha⟩
  · rw [hI,Finset.sum_empty,ite_eq_right hT]
  · have he := HI e (by rw [hI]; simp)
    have hf := HI f (by rw [hI]; simp)
    rw [hI,Finset.sum_pair hef,ite_eq_right hT]
    exact oriented_interior_pair_cancel p e.1 f.1 e.2 f.2 (hn _ he.1) (hn _ hf.1) hp hm
  · have he := HI e (by rw [hI]; simp)
    rw [hI,Finset.sum_singleton,ite_eq_left hT,← he.2]
    exact oriented_boundary_incidence p e.1 e.2 (hn _ he.1) hp (fun j => he.2.symm ▸ ha j)

theorem oriented_ledger_from_local_incidence {d : ℕ} {V : Type*}
    (S : Finset (Fin (d+2) → V)) (p : V → Fin (d+2) → ℝ)
    (T : Finset (Fin (d+1) → V))
    (hActive : ∀ v, Active (orientedChain T (down p)) v → Active (orientedChain S p) v ∧ p v 0 = 0)
    (hn : ∀ w ∈ S, (BaryMatrix p w).det ≠ 0)
    (hLocal : ∀ a, ¬ offFace p a → LocalFacetIncidence S p T a)
    (hChild : FacetLedger d (orientedChain T (down p)) (down p)) :
    FacetLedger (d+1) (orientedChain S p) p :=
  facetLedger_of_face_coefficients _ _ _ hActive
    (fun a ha => oriented_incidence_coefficients S p T a hn (hLocal a ha)) hChild

end KiwiLean.Wave4_5


namespace KiwiLean.Wave4_5

/-- The oriented height functional of an ordered facet, in homogeneous
barycentric coordinates. Its sign distinguishes the two sides. -/
noncomputable def facetHeight {d : ℕ} {V : Type*} (p : V → Fin (d+2) → ℝ)
    (a : Fin (d+1) → V) : (Fin (d+2) → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i : Fin (d+2), ((-1 : ℝ)^(i : ℕ) *
    (Matrix.of (fun r k : Fin (d+1) => p (a k) (i.succAbove r))).det) * x i
  map_add' x y := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' t x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem facetHeight_eq_cone_det {d : ℕ} {V : Type*} (p : V → Fin (d+2) → ℝ)
    (a : Fin (d+1) → V) (x : Fin (d+2) → ℝ) :
    facetHeight p a x = (Matrix.of (fun i j => Fin.cons (x i) (fun k => p (a k) i) j)).det := by
  rw [Matrix.det_succ_column_zero]
  change (∑ i : Fin (d+2), _) = _
  apply Finset.sum_congr rfl
  intro i _
  have HE : (Matrix.of (fun i j => Fin.cons (x i) (fun k => p (a k) i) j)).submatrix i.succAbove Fin.succ =
        Matrix.of (fun r k : Fin (d+1) => p (a k) (i.succAbove r)) := by rfl
  rw [HE]
  simp only [Matrix.of_apply,Fin.cons_zero]
  ring

theorem facetHeight_zero_on_facet {d : ℕ} {V : Type*} (p : V → Fin (d+2) → ℝ)
    (a : Fin (d+1) → V) (j : Fin (d+1)) :
    facetHeight p a (p (a j)) = 0 := by
  rw [facetHeight_eq_cone_det]
  apply Matrix.det_zero_of_column_eq (i := 0) (j := j.succ) (Fin.succ_ne_zero j).symm
  intro i
  simp

theorem facetHeight_coned {d : ℕ} {V : Type*} (p : V → Fin (d+2) → ℝ)
    (w : Fin (d+2) → V) (j : Fin (d+2)) :
    facetHeight p (Facet w j) (p (w j)) = (BaryMatrix p (coned w j)).det := by
  rw [facetHeight_eq_cone_det]
  congr 1
  ext i k
  refine Fin.cases ?_ (fun a => ?_) k <;> simp [BaryMatrix,coned]

end KiwiLean.Wave4_5
