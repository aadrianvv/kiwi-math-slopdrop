module

public import KiwiLean.SpeyerP2bcSupport.P2cCubicExtract
public import KiwiLean.SpeyerP2bcSupport.ActualDegree

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer KiwiLean.Speyer.Structure Matroid Set Polynomial
open scoped Classical BigOperators Polynomial

theorem localLowerCubic_eq {E : Type*} {n : ℕ} (M : Matroid E)
    (L : List E) (x : Fin (n+1)→ℝ) (d : ℕ) (hd : d≠0) :
    localLowerCubic M L x d = localCubic M L x (d-1) := by
  unfold localLowerCubic lowerCubicNumerator previousCoeff localCubic cubicNumerator
  simp [hd]

theorem actual_cubic_connected_difference {E : Type*} [Finite E]
    (M : Matroid E) {e : E} (hM : CircuitConnected M) (hsize : 2 < M.E.ncard)
    (he : e ∈ M.E) (hD : CircuitConnected (M ＼ {e})) (hK : CircuitConnected (M ／ {e}))
    (hr : 4 ≤ M.eRank.toNat) :
    ∃ (n : ℕ) (f : Fin (n+1) → E) (z : Fin (n+1) → ℝ),
      Function.Injective f ∧ Function.Injective z ∧
      range f=(M ＼ {e}).E ∧ range f=(M ／ {e}).E ∧
      (actualG M).coeff 3 - (actualG (M ＼ {e})).coeff 3 - (actualG (M ／ {e})).coeff 3 =
        ∑ s : FixedOrder (n+1), localMixedCubic (M ＼ {e}) (M ／ {e})
          (List.ofFn (f ∘ s)) (z ∘ s) (M.eRank.toNat-3) := by
  classical
  let D := M ＼ {e}
  let K := M ／ {e}
  obtain ⟨hl,hc⟩ := connected_nonloop_and_noncoloop M hM (by omega) he
  have hnC := connected_no_coloops M hM (by omega)
  have hDE : D.E = M.E \ {e} := Matroid.delete_ground M {e}
  have hKE : K.E = M.E \ {e} := Matroid.contract_ground M {e}
  have hDsz : 1 < D.E.ncard := by
    rw [hDE,Set.ncard_sdiff_singleton_of_mem he]
    omega
  have hDC := connected_no_coloops D hD hDsz
  obtain ⟨hRD,hRK⟩ := true_minor_ranks M hl hc
  change matroidRankNat D = matroidRankNat M at hRD
  change matroidRankNat K + 1 = matroidRankNat M at hRK
  let k := M.E.ncard-3
  let n := k+1
  have hn : M.E.ncard = n+2 := by dsimp [n,k]; omega
  obtain ⟨f,hfi,hf,hf0⟩ := enumerate_ground_from_mark M he n hn
  let f' (i : Fin (n+1)) := f i.succ
  have hf'i : Function.Injective f' := hfi.comp (Fin.succ_injective _)
  have hf'D : Set.range f' = D.E := by
    have H := old_traversal_range f hfi (Equiv.refl (Fin (n+1)))
    simpa [f',hf,hf0,hDE] using H
  have hf'K : Set.range f' = K.E := hf'D.trans (hDE.trans hKE.symm)
  let z (i : Fin (n+2)) : ℝ := i.val
  have hzi : Function.Injective z := fun a b h => Fin.ext (by change (a.val : ℝ) = (b.val : ℝ) at h; exact_mod_cast h)
  let z' (i : Fin (n+1)) := z i.succ
  have hz'i : Function.Injective z' := hzi.comp (Fin.succ_injective _)
  change D.eRank.toNat = M.eRank.toNat at hRD
  change K.eRank.toNat + 1 = M.eRank.toNat at hRK
  have GM := actualG_connected_cubic_as_raw M hM f hfi hf (by omega) z hzi
  have GD := actualG_connected_cubic_as_raw D hD f' hf'i hf'D (by omega) z' hz'i
  have GK := actualG_connected_cubic_as_raw K hK f' hf'i hf'K (by omega) z' hz'i
  rw [hRD] at GD
  have GK' : (actualG K).coeff 3 =
      ∑ s : FixedOrder (k+2), localLowerCubic K (List.ofFn (f' ∘ s)) (z' ∘ s) (M.eRank.toNat-3) := by
    have hne : M.eRank.toNat-3 ≠ 0 := by omega
    simp_rw [localLowerCubic_eq K _ _ (M.eRank.toNat-3) hne]
    simpa only [show M.eRank.toNat-3-1=K.eRank.toNat-3 by omega] using GK
  refine ⟨k+1,f',z',hf'i,hz'i,hf'D,hf'K,?_⟩
  rw [GM,GD,GK']
  exact actual_global_cubic_difference M (k+1) f hfi hf hf0 hl hnC hDC z hzi (M.eRank.toNat-3)

#print axioms actual_cubic_connected_difference
end KiwiLean.Speyer.Structure.Cells
