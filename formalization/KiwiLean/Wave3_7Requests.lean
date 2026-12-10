import KiwiLean.Wave3_7WedgeFit
import KiwiLean.Wave3_7Reindex
import KiwiLean.Wave3_7SignedCount

/-! The period prescription as literal requests in a single ambient lattice. -/
namespace KiwiLean.Wave3_7
open Finset Set Polynomial
noncomputable section

abbrev GraftRequest (J : Type*) [Fintype J] := Σ Q : Set (J → ℝ), PreparedOrthantGraft Q

private def bundleAxes (J : Type*) [Fintype J] {d : ℕ} (hJ : Fintype.card J=d+2)
    (B : LowerPackage d) : WedgeAxis (d-B.i+1) B.i ≃ J :=
  Fintype.equivOfCardEq (by
    simp [WedgeAxis,hJ]; have := B.hi; omega)

private def oneRequest (J : Type*) [Fintype J] {d : ℕ} (hJ : Fintype.card J=d+2)
    (B : LowerPackage d) (m : ℕ) (hm : 0<m) : GraftRequest J :=
  let D := (prepare_wedge_graft (d-B.i) B.i B.caps.a B.p B.caps.U m B.caps.a_pos B.hp
    B.caps.U_pos hm).some
  ⟨_,D.reindex (bundleAxes J hJ B)⟩

private def bundleRequests (J : Type*) [Fintype J] {d : ℕ} (hJ : Fintype.card J=d+2)
    (B : LowerPackage d) : List (GraftRequest J) :=
  B.caps.scales.attach.map fun m => oneRequest J hJ B m.val (B.caps.scales_pos _ m.property)

private theorem bundle_count (J : Type*) [Fintype J] {d : ℕ} (hJ : Fintype.card J=d+2)
    (B : LowerPackage d) (k : ℕ) (hk : 0<k) :
    ((bundleRequests J hJ B).map fun t => ((dilatedLattice k t.1).ncard:ℚ)).sum = B.count k := by
  simp only [bundleRequests,List.map_map,Function.comp_def,oneRequest,coordImage_count]
  unfold LowerPackage.count
  rw [← List.attach_map_val (l := B.caps.scales) (f := fun m => (Nat.card (Wedge _ _ _ _ (m*k) (fun _ : Fin B.i => 1) (fun _ => 1)):ℚ))]
  apply congrArg List.sum
  apply List.map_congr_left
  intro m _
  rw [wedge_scaled_count _ _ _ _ _ _ k hk (B.caps.scales_pos _ m.property) B.caps.U_pos]

private theorem many_counts (J : Type*) [Fintype J] {d : ℕ} (hJ : Fintype.card J=d+2)
    (L : List (LowerPackage d)) (k : ℕ) (hk : 0<k) :
    ((L.flatMap (bundleRequests J hJ)).map fun t => ((dilatedLattice k t.1).ncard:ℚ)).sum =
      (L.map fun B => B.count k).sum := by
  induction L with
  | nil => simp
  | cons B L ih => simp only [List.flatMap_cons,List.map_append,List.sum_append,bundle_count J hJ B k hk,
      ih,List.map_cons,List.sum_cons]

/-- All signed terms are literal operations in the *same* coordinate space. The
positive terms come with their prepared corner grafts. Every cut occurs with
positive integral scale, and repeated cuts are expanded into the list. -/
theorem signed_request_periods (d : ℕ) (J : Type*) [Fintype J] (hJ : Fintype.card J=d+2)
    (target : ℕ → ℕ) (hp : ∀ j≤d+1, 0<target j) :
    ∃ (L : List (GraftRequest J)) (cuts : List ℕ) (Q : ℚ[X]) (F : ℕ → ℕ → ℚ),
      (∀ m ∈ cuts, 0<m) ∧
      (∀ k : ℕ, 0<k →
        (L.map fun B => ((dilatedLattice k B.1).ncard:ℚ)).sum -
          (cuts.map fun m => (Nat.card (StrictCut (Fintype.card J) (target (d+1)) (m*k)):ℚ)).sum =
        Q.eval (k:ℚ) + ∑ j ∈ range (d+2), (k:ℚ)^j*F j k) ∧
      ∀ j≤d+1, ∀ t, (∀ k : ℕ, F j (k+t) = F j k) ↔ target j ∣ t := by
  obtain ⟨L,cuts,D,Q,F,hcuts,_,hcount,hF⟩ := signed_count_periods d target hp
  refine ⟨L.flatMap (bundleRequests J hJ),(List.replicate D cuts).flatten,Q,F,?_,?_,hF⟩
  · intro m hm
    obtain ⟨l,hl,hm⟩ := List.mem_flatten.mp hm
    have := (List.mem_replicate.mp hl).2; subst l
    exact hcuts m hm
  · intro k hk
    simpa [many_counts J hJ _ k hk,hJ] using hcount k

#print axioms signed_request_periods
end
end KiwiLean.Wave3_7
