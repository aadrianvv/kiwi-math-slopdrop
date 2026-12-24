import OAI.RepresentationTheory.Saxl.BandPairing
import OAI.RepresentationTheory.UniversalSquare.Specht.ColumnReorder
import OAI.RepresentationTheory.UniversalSquare.Contraction.GeneralDetection
/-! Scoped Lean 4.35 port of Band/OddPath and Specht/ColumnReorder from OpenAI's Universal Tensor Squares.
https://github.com/openai/math/tree/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/RepresentationTheory/UniversalSquare .
Apache-2.0; see formalization/optional/s0047-split-square/LICENSE-openai-math.
Global imports are replaced with the exact dependencies of these declarations. -/
namespace OAI.Saxl.Columns
noncomputable section
open scoped TensorProduct

def dualBlockWord (rs : List ℕ) (N : ℕ → Band.Mat) : WordSpace rs.sum 4 :=
  ∑ π : Perms rs, sg π • Path.pureWord
    (fun q => N (row (perm π (enumerate rs q))))

lemma chainFunctional_dualBlockWord (rs : List ℕ) (N : ℕ → Band.Mat) (p : ℕ) :
    Path.chainFunctional rs.sum p (dualBlockWord rs N) = segments p rs N := by
  rw [dualBlockWord, map_sum]
  simp_rw [map_smul, Path.chainFunctional_pure]
  exact sum_chain rs p N

theorem odd_path_ordered_contraction (r : ℕ) (rs : List ℕ)
    (hrs : ∀ a ∈ rs, 1 ≤ a ∧ a ≤ 4) (hn : rs.sum = 2*r+1) :
    dotProduct
      (fun w : Fin (2*r+1) → Fin 4 =>
        dualBlockWord rs (fun i => Band.conjugation (Band.basis i))
          (w ∘ Fin.cast hn))
      (Path.bandWord r) ≠ 0 := by
  have h := Band.conjugation_blocks_ne_zero rs hrs
  rw [← Band.segments_conjugation rs 1,
    ← chainFunctional_dualBlockWord rs (fun i => Band.conjugation (Band.basis i)) 1] at h
  have hc : Path.chainFunctional (2*r+1) 1
      (fun w => dualBlockWord rs (fun i => Band.conjugation (Band.basis i))
        (w ∘ Fin.cast hn)) =
      Path.chainFunctional rs.sum 1
        (dualBlockWord rs (fun i => Band.conjugation (Band.basis i))) := by
    have aux : ∀ (m n : ℕ) (h : m = n) (x : WordSpace m 4),
        Path.chainFunctional n 1 (fun w => x (w ∘ Fin.cast h)) =
          Path.chainFunctional m 1 x := by
      intro m n h x
      subst n
      rfl
    exact aux _ _ hn _
  rw [← hc, Path.chainFunctional_endpoint] at h
  exact (mul_ne_zero_iff.mp h).2


lemma mapped_placed_columns {rs : List ℕ} {μ : YoungDiagram}
    (e : Cells rs ≃ μ.cells)
    (hr : ∀ c, (e c).val.1 = row c)
    (hc : ∀ c d, (e c).val.2 = (e d).val.2 ↔ col c = col d)
    (N : ℕ → Band.Mat) :
    wordMap (fun (i : Fin (μ.colLen 0)) (a : Fin 4) =>
      N i.val (Path.parts a).1 (Path.parts a).2)
      (polytabloid ((enumerate rs).trans e)) = dualBlockWord rs N := by
  classical
  have hg : columnGroup ((enumerate rs).trans e) =
      fiberGroup (fun i : Fin rs.sum => col (enumerate rs i)) := by
    apply Subgroup.ext
    intro g
    change (∀ i, (e (enumerate rs (g i))).val.2 = (e (enumerate rs i)).val.2) ↔ _
    simp only [hc]
    rfl
  let := Fintype.ofFinite (fiberGroup (fun i : Fin rs.sum => col (enumerate rs i)))
  rw [polytabloid_eq_altWord, hg, altWord_inverse_sum, map_sum]
  unfold dualBlockWord
  symm
  apply Fintype.sum_equiv (Equiv.ofBijective (listColumnPerm rs) (listColumnPerm_bijective rs))
  intro π
  simp only [Equiv.ofBijective_apply, map_smul]
  rw [listColumnPerm_sign]
  congr 1
  funext w
  rw [wordMap_single]
  unfold Path.pureWord
  apply Finset.prod_congr rfl
  intro q hq
  apply congrArg (fun i => N i (Path.parts (w q)).1 (Path.parts (w q)).2)
  change row (perm π (enumerate rs q)) = (e (enumerate rs ((listColumnPerm rs π).val q))).val.1
  rw [hr]
  simp only [listColumnPerm, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]


def columnWedge (r : ℕ) (N : ℕ → Band.Mat) : WordSpace r 4 :=
  ∑ π : Equiv.Perm (Fin r), (((Equiv.Perm.sign π : ℤ) : ℂ)) •
    Path.pureWord (fun i => N (π i).val)

lemma dualBlockWord_cons (r : ℕ) (rs : List ℕ) (N : ℕ → Band.Mat) :
    dualBlockWord (r::rs) N = positionProduct finSumFinEquiv.symm
      (columnWedge r N) (dualBlockWord rs N) := by
  classical
  funext w
  change (∑ π : Perms (r::rs), sg π • Path.pureWord
    (fun q => N (row (perm π (enumerate (r::rs) q))))) w =
    columnWedge r N (leftWord finSumFinEquiv.symm w) *
      dualBlockWord rs N (rightWord finSumFinEquiv.symm w)
  simp only [Perms, Fintype.sum_prod_type, sg, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, columnWedge, dualBlockWord]
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro π hπ
  apply Finset.sum_congr rfl
  intro σ hσ
  have hp : Path.pureWord (fun q => N (row (perm (rs := r::rs) (π,σ) (enumerate (r::rs) q)))) w =
      Path.pureWord (fun q => N (π q).val) (leftWord finSumFinEquiv.symm w) *
        Path.pureWord (fun q => N (row (perm σ (enumerate rs q))))
          (rightWord finSumFinEquiv.symm w) := by
    unfold Path.pureWord
    change (∏ i : Fin (r + rs.sum), N (row (perm (rs := r::rs) (π, σ)
      (enumerate (r::rs) i))) (Path.parts (w i)).1 (Path.parts (w i)).2) = _
    rw [Fin.prod_univ_add]
    congr 1
    · apply Finset.prod_congr rfl
      intro i hi
      erw [enumerate_left r rs i]
      rfl
    · apply Finset.prod_congr rfl
      intro i hi
      erw [enumerate_right r rs i]
      rfl
  rw [hp]
  ring

end
end OAI.Saxl.Columns

