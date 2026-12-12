module

public import KiwiLean.SpeyerP2bcSupport.P2bBraidInversion
public import KiwiLean.SpeyerP2bcSupport.P2bGenericActiveIndependence
public import KiwiLean.SpeyerP2bcSupport.P2bLatticeDifference

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open scoped Classical BigOperators

variable {n : ℕ}

theorem shifted_braid_active_has_leaf_pivot (p q : Equiv.Perm (Fin (n+1)))
    (J K : Finset (Fin n)) (x w : Fin (n+1) → ℝ) (hw : LinearIndependent ℚ w)
    (hj : ∀ i ∈ J, x (p i.castSucc) = x (p i.succ))
    (hk : ∀ i ∈ K, (x+w) (q i.castSucc) = (x+w) (q i.succ)) :
    LeafPivot (fun i : J ⊕ K =>
      (Sum.elim (fun j : J => braidArrow p j) (fun k : K => braidArrow q k) i).coords) := by
  apply rootFamily_leaf_pivot
  let a (i : J) (v : Fin (n+1)) : ℚ := (braidArrow p i).coords v
  let b (i : K) (v : Fin (n+1)) : ℚ := (braidArrow q i).coords v
  have ha : LinearIndependent ℚ a :=
    (braid_arrow_linearIndependent p).comp (fun j : J => j.val) Subtype.val_injective
  have hb : LinearIndependent ℚ b :=
    (braid_arrow_linearIndependent q).comp (fun j : K => j.val) Subtype.val_injective
  have zeroPair (m : Equiv.Perm (Fin (n+1))) (i : Fin n) (y : Fin (n+1) → ℝ)
      (h : y (m i.castSucc)=y (m i.succ)) :
      rationalRealPair y (fun v => ((braidArrow m i).coords v : ℚ)) = 0 := by
    have H (j : Fin (n+1)) :
        (∑ v, ((basisCoord j v : ℤ) : ℝ) * y v) = y j := by
      rw [Finset.sum_eq_single j]
      · simp [basisCoord]
      · intro v _ hv
        simp [basisCoord,Pi.single_eq_of_ne hv]
      · simp
    rw [RootArrow.coords_sub]
    change (∑ v, (((basisCoord (m i.castSucc) v-basisCoord (m i.succ) v : ℤ) : ℚ) : ℝ) * y v) = 0
    push_cast
    simp only [sub_mul,Finset.sum_sub_distrib,H,h,sub_self]
  have C := affine_active_families_independent a b ha hb x w hw
    (fun j=>zeroPair p j x (hj j j.property)) (fun k=>zeroPair q k (x+w) (hk k k.property))
  convert C using 1
  funext i v
  cases i <;> rfl

variable {I V : Type*} [Fintype I] [DecidableEq I]

theorem normalCoordinates_unit (a : I → V → ℤ) (i : I) :
    normalCoordinates a (unitCoord i) = a i := by
  funext v
  change (∑ e : I, unitCoord i e*a e v) = a i v
  rw [Finset.sum_eq_single i]
  · simp [unitCoord]
  · intro j _ hn
    simp [unitCoord,Pi.single_eq_of_ne hn]
  · simp

theorem forest_real_cone_clears (a : I → V → ℤ) (ha : LeafPivot a) (L : List I)
    (hL : L.Nodup) (hU : L.toFinset = Finset.univ) :
    latticeDifferences (L.map a)
      (latticeIndicator {q : V → ℤ |
        ∃ c : I → ℝ, (∀ e, 0 ≤ c e) ∧ (∀ v, (∑ e, c e * (a e v : ℝ)) = q v)}) =
      latticeDelta := by
  have H : {q : V → ℤ | ∃ c : I → ℝ, (∀ e, 0 ≤ c e) ∧
      (∀ v, (∑ e, c e * (a e v : ℝ)) = q v)} =
      (normalCoordinates a) '' orthantFace ∅ := by
    ext q
    change (∃ c : I → ℝ, (∀ e, 0 ≤ c e) ∧ (∀ v, (∑ e, c e * (a e v : ℝ)) = q v)) ↔ _
    rw [real_normal_cone_iff_integer a ha q]
    simp [orthantFace]
  rw [H]
  have E := latticeDifferences_orthant_eq_delta (normalCoordinates a)
    (normalCoordinates_injective a ha) L hL hU
  simp only [normalCoordinates_unit,imageOrthant] at E
  exact E

#print axioms shifted_braid_active_has_leaf_pivot
#print axioms forest_real_cone_clears
end KiwiLean.Speyer.Structure.Cells
