module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerMixedDualCompatibility
public import KiwiLean.SpeyerP2aFullSupport.SpeyerMixedNormalValuation

@[expose] public section

namespace KiwiLean.Speyer.Structure.Cells
open Set
open scoped BigOperators Classical
variable {n : ℕ}

noncomputable def barycenterLabels (z : Fin (n+1) → ℝ) : RealZeroSum n :=
  centerAnchor (fun i => z i.succ-z 0)

theorem barycenter_diff (z : Fin (n+1) → ℝ) (i j : Fin (n+1)) :
    diffRow i j (barycenterLabels z) = z i-z j := by
  rw [barycenterLabels,diffRow_center]
  have H (k : Fin (n+1)) : anchor (fun i => z i.succ-z 0) k = z k-z 0 := by
    refine Fin.cases (by simp [anchor]) (fun _ => rfl) k
  rw [H,H]
  ring

set_option maxHeartbeats 1800000 in
theorem shifted_pair_offdiag (s t : FinOrder (n+1)) (hst : s≠t) (d : RealZeroSum n)
    (tr : ∀ x : RealZeroSum n, Disjoint (tiedSpan (orderRow s) (tiedIndices (orderRow s) x))
      (tiedSpan (orderRow t) (tiedIndices (orderRow t) (x-d))))
    (z : Fin (n+1) → ℝ) (hz : Function.Injective z) :
    let a := pairRows s t
    let b := pairLevels t d
    (∑ x : Vertices a b, (∏ j : ↥(active a b x.val),
      - (z (pairEdgeLeft s t j.val) - z (pairEdgeRight s t j.val)))⁻¹) = 0 := by
  intro a b
  let _ : DecidableEq (Fin n) := Classical.decEq _
  by_cases hn : (cell a b).Nonempty
  · let Q := Vertices a b
    let e (x : Q) : Fin n ≃ ↥(active a b x.val) :=
      (Fintype.equivFinOfCardEq (pairVertexChart_card s t d x (tr x.val))).symm
    let ch (x : Q) := pairVertexChart s t d x (tr x.val)
    let l (x : Q) (j : Fin n) := pairEdgeLeft s t (e x j).val
    let r (x : Q) (j : Fin n) := pairEdgeRight s t (e x j).val
    let R (x : Q) : RealZeroSum n ≃ₗ[ℝ] (Fin n → ℝ) :=
      (ch x).trans (LinearEquiv.piCongrLeft ℝ (fun _ => ℝ) (e x)).symm
    have Rapp (x : Q) (v : RealZeroSum n) (j : Fin n) : R x v j = diffRow (l x j) (r x j) v := by
      change a (e x j).val v = _
      exact congrArg (fun F : RealZeroSum n →ₗ[ℝ] ℝ => F v) (pairRows_eq_diff s t (e x j).val)
    have Rinv (x : Q) (j : Fin n) : (R x).symm (celUnit j) = (ch x).symm (celUnit (e x j)) := by
      apply (R x).injective
      rw [LinearEquiv.apply_symm_apply]
      funext i
      change celUnit j i = (ch x) ((ch x).symm (celUnit (e x j))) (e x i)
      rw [LinearEquiv.apply_symm_apply]
      simp [celUnit,Pi.single_apply,(e x).injective.eq_iff]
    have hf (x : Q) : Function.Bijective (integerRows (l x) (r x)) := by
      apply real_rows_to_integer
      convert (R x).bijective.comp centerAnchor_bij using 1
      funext u j
      rw [Function.comp_apply,Rapp,diffRow_center]
    let C (x : Q) := rootDualChart (l x) (r x) (hf x)
    let ev : (RealZeroSum n →ₗ[ℝ] ℝ) →+ ℝ :=
      {toFun := fun f => f (barycenterLabels z), map_zero' := rfl, map_add' := fun _ _ => rfl}
    let L := ev.comp (objectivePair (n:=n))
    let S := (Finset.univ : Finset ((x : Q) × ↥(active a b x.val))).image
      (fun p => (ch p.1).symm (celUnit p.2))
    have hS : 0 ∉ S := by
      rintro H
      obtain ⟨⟨x,j⟩,_,h⟩ := Finset.mem_image.mp H
      have E := congrFun (congrArg (ch x) h) j
      simp [celUnit] at E
    obtain ⟨T,hT⟩ := generic_tilt S hS
    have tilt (x : Q) (j : ↥(active a b x.val)) : T ((ch x).symm (celUnit j)) ≠ 0 :=
      hT _ (Finset.mem_image.mpr ⟨⟨x,j⟩,Finset.mem_univ _,rfl⟩)
    have rootScore (i j : Fin (n+1)) :
        L (Additive.ofMul (latticeRoot j i)) = z i-z j := by
      change objectivePair (Additive.ofMul (latticeRoot j i)) (barycenterLabels z) = _
      rw [objectivePair_root,barycenter_diff]
    have hs (x : Q) (j : Fin n) : L (Additive.ofMul (C x (axisGen j))) = z (l x j)-z (r x j) := by
      have H : C x (axisGen j) = latticeRoot (r x j) (l x j) := rowDual_generator (l x) (r x) (hf x) j
      exact (congrArg (fun g : RootLattice n => L (Additive.ofMul g)) H).trans (rootScore (l x j) (r x j))
    have hne (x : Q) (j : Fin n) : l x j ≠ r x j := by
      unfold l r
      cases (e x j).val with
      | inl i => exact fun he => Fin.castSucc_lt_succ.ne (s.injective he)
      | inr i => exact fun he => Fin.castSucc_lt_succ.ne (t.injective he)
    obtain ⟨i,j,hi,hj⟩ := order_inversion_of_ne s t hst
    let p := latticeRoot j i
    have hp : L (Additive.ofMul p) ≠ 0 := by rw [rootScore]; exact sub_ne_zero.mpr (fun he => hi.ne (congrArg s.symm (hz he)))
    have hline := pair_bounds_of_inversion s t d i j hi hj
    have K := normal_reciprocal_sum_zero (J:=Fin n) (G:=RootLattice n) a b (pairRows_pointed s t) ch (fun _ _ _ => rfl)
      T tilt hn e C objectivePair (fun x g j => by
        rw [←Rinv]
        exact objective_rootDual_coordinate (l x) (r x) (hf x) (R x) (Rapp x) g j)
      L (fun x j => by rw [hs]; exact sub_ne_zero.mpr (fun he => hne x j (hz he))) p hp
      (by rw [objectivePair_root]; exact hline.1) (by rw [objectivePair_root]; exact hline.2)
    rw [←K]
    apply Finset.sum_congr rfl
    intro x _
    simp only [hs]
    congr 1
    exact ((e x).prod_comp (fun j => -(z (pairEdgeLeft s t j.val)-z (pairEdgeRight s t j.val)))).symm
  · have H : IsEmpty (Vertices a b) := ⟨fun x => hn ⟨x.val,x.property.1⟩⟩
    simp

#print axioms shifted_pair_offdiag
end KiwiLean.Speyer.Structure.Cells
