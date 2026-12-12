module

public import KiwiLean.SpeyerP2bcSupport.P2cCubicAbelSign

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer KiwiLean.Speyer.Structure.Penultimate Matroid Polynomial Set
open scoped Classical BigOperators Polynomial

theorem chart_preserves_circuit_spanning {E : Type*} [Finite E] {n : ℕ}
    (D K : Matroid E) (f : Fin n→E) (hf : Function.Injective f)
    (hD : range f=D.E) (C : Set E) (hC : D.IsCircuit C) (hK : K.Spanning C) :
    (D.comap f).IsCircuit (f ⁻¹' C) ∧ (K.comap f).Spanning (f ⁻¹' C) := by
  let C₀ := f ⁻¹' C
  have E : f '' C₀ = C := image_preimage_eq_of_subset (hC.subset_ground.trans hD.ge)
  constructor
  · rw [Matroid.isCircuit_iff]
    refine ⟨comap_dep_iff.mpr (Or.inl (E.symm ▸ hC.dep)),?_⟩
    intro X hx hs
    have Xdep : D.Dep (f '' X) := by
      rcases comap_dep_iff.mp hx with hd|hd
      · exact hd
      · exact (hd.2 hf.injOn).elim
    have XE : f '' X = C := (Matroid.isCircuit_iff.mp hC).2 Xdep
      (E ▸ image_mono hs)
    exact hf.image_injective (XE.trans E.symm)
  · have H : C₀⊆(K.comap f).E := preimage_mono hK.subset_ground
    rw [spanning_iff_closure_eq H,comap_closure_eq,E,hK.closure_eq,comap_ground_eq]

theorem actual_cubic_connected_step_of_spanning_circuit {E : Type*} [Finite E]
    (M : Matroid E) {e : E} (hM : CircuitConnected M) (hsize : 2 < M.E.ncard)
    (he : e ∈ M.E) (hD : CircuitConnected (M ＼ {e})) (hK : CircuitConnected (M ／ {e}))
    (hr : 4 ≤ M.eRank.toNat) {C : Set E}
    (hC : (M ＼ {e}).IsCircuit C) (hs : (M ／ {e}).Spanning C) :
    (actualG (M ＼ {e})).coeff 3 + (actualG (M ／ {e})).coeff 3 ≤ (actualG M).coeff 3 := by
  let D := M ＼ {e}
  let K := M ／ {e}
  obtain ⟨hl,hc⟩ := connected_nonloop_and_noncoloop M hM (by omega) he
  obtain ⟨RD,RK⟩ := true_minor_ranks M hl hc
  change D.eRank.toNat=M.eRank.toNat at RD
  change K.eRank.toNat+1=M.eRank.toNat at RK
  obtain ⟨n,f,z,hf,hz,hfD,hfK,H⟩ := actual_cubic_connected_difference M hM hsize he hD hK hr
  let D₀ := D.comap f
  let K₀ := K.comap f
  have gD : D₀.E=univ := chart_ground D f hfD
  have gK : K₀.E=univ := chart_ground K f hfK
  have dsize : 1<D.E.ncard := by
    change 1<(M ＼ {e}).E.ncard
    rw [delete_ground,ncard_sdiff_singleton_of_mem he]
    omega
  have ksize : 1<K.E.ncard := by
    change 1<(M ／ {e}).E.ncard
    rw [contract_ground,ncard_sdiff_singleton_of_mem he]
    omega
  have hCD₀ (i : Fin (n+1)) : ¬D₀.IsColoop i := by
    rw [chart_coloop D f hf hfD i]
    exact (connected_nonloop_and_noncoloop D hD dsize (hfD ▸ mem_range_self i)).2
  have hNK₀ (i : Fin (n+1)) : K₀.IsNonloop i := by
    rw [chart_nonloop K f i]
    exact (connected_nonloop_and_noncoloop K hK ksize (hfK ▸ mem_range_self i)).1
  have rK₀ : K₀.eRank.toNat=K.eRank.toNat := by rw [chart_rank K f hfK]
  have h2 : 2 ≤ n+1 := by
    have Q : K.E.ncard = n+1 := by rw [←hfK,ncard_range_of_injective hf,Nat.card_fin]
    omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  subst n
  obtain ⟨hC₀,hS₀⟩ := chart_preserves_circuit_spanning D K f hf hfD C hC hs
  obtain ⟨a,ha⟩ := hC₀.nonempty
  obtain ⟨I,hI,_,_,hp⟩ := cubic_ray_nonneg_of_spanning_circuit D₀ K₀ hC₀ hS₀ a ha
  have Q := cubic_mixed_chamber_nonnegative D₀ K₀ gD gK hCD₀ hNK₀ (by omega) I hI a
    (fun F hF hn => hp F hF (by rwa [gK])) z hz
  have hJ : K₀.eRank.toNat-2=M.eRank.toNat-3 := by omega
  rw [hJ] at Q
  have E (A : Matroid E) (s : FixedOrder (k+2)) :
      orderBasisFlag (A.comap f) s = (fun i=>rankJump A (List.ofFn (f ∘ s)) i.val) :=
    funext (chart_jump A f s)
  change 0 ≤ ∑ s : FixedOrder (k+2), quotientProduct (orderBasisFlag (K.comap f) s) (z ∘ s) *
      (basisFactor (orderBasisFlag (D.comap f) s) (z ∘ s)).coeff (M.eRank.toNat-3) *
      (filteredRoots (orderBasisFlag (D.comap f) s) (z ∘ s) (Fin.last (k+1))).coeff 1 /
        adjacentDenom (List.ofFn (z ∘ s)) at Q
  simp_rw [E] at Q
  have H' : (actualG M).coeff 3-(actualG D).coeff 3-(actualG K).coeff 3 =
      ∑ s : FixedOrder (k+2), localMixedCubic D K (List.ofFn (f ∘ s)) (z ∘ s) (M.eRank.toNat-3) := H
  unfold localMixedCubic at H'
  rw [←H'] at Q
  linarith

#print axioms actual_cubic_connected_step_of_spanning_circuit
end KiwiLean.Speyer.Structure.Cells
