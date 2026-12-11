module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerMixedPairing

@[expose] public section

namespace KiwiLean.Speyer.Structure.Cells
open Set
open scoped BigOperators Classical
variable {n : ℕ}

noncomputable def tiedIndices {I : Type*} [Fintype I] (a : I → RealZeroSum n →ₗ[ℝ] ℝ)
    (x : RealZeroSum n) : Finset I := Finset.univ.filter (fun i => a i x=0)

noncomputable def activeSumChart (s t : FinOrder (n+1)) (c x : RealZeroSum n) :
    (↥(tiedIndices (orderRow s) x)) ⊕ (↥(tiedIndices (orderRow t) (x-c))) ≃
      ↥(active (pairRows s t) (pairLevels t c) x) where
  toFun j := match j with
    | .inl i => ⟨.inl i.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp i.property).2⟩⟩
    | .inr i => ⟨.inr i.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,sub_eq_zero.mp
        (by simpa only [pairRows,pairLevels,Sum.elim_inr,map_sub] using (Finset.mem_filter.mp i.property).2)⟩⟩
  invFun j := match hj : j.val with
    | .inl i => .inl ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
        have h := (Finset.mem_filter.mp j.property).2
        rw [hj] at h
        exact h⟩⟩
    | .inr i => .inr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
        have h := (Finset.mem_filter.mp j.property).2
        rw [hj] at h
        rw [map_sub]
        exact sub_eq_zero.mpr h⟩⟩
  left_inv := by rintro (i|i) <;> rfl
  right_inv := by
    rintro ⟨i,hi⟩
    cases i <;> rfl

theorem pairRows_pointed (s t : FinOrder (n+1)) :
    ∀ d : RealZeroSum n, (∀ i, pairRows s t i d=0) → d=0 := by
  intro d hd
  have H := coords_antitone_of_adjacent s d (fun i => (hd (.inl i)).ge)
  have K := coords_antitone_of_adjacent s (-d) (fun i => by rw [map_neg]; have H : orderRow s i d = 0 := hd (.inl i); rw [H,neg_zero])
  have E (i j : Fin (n+1)) (h : i≤j) : d.val (s i) = d.val (s j) :=
    le_antisymm (by have a := K h; change -d.val (s j) ≤ -d.val (s i) at a; linarith) (H h)
  have D (i : Fin (n+1)) : d.val i = d.val (s 0) := by
    have H := E 0 (s.symm i) (Fin.zero_le _)
    rw [s.apply_symm_apply] at H
    exact H.symm
  have B : (∑ i, d.val i)=0 := d.property
  simp only [D, Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at B
  have F : d.val (s 0)=0 := (mul_eq_zero.mp B).resolve_left (by positivity)
  apply Subtype.ext
  funext i
  exact (D i).trans F

theorem active_pair_independent (s t : FinOrder (n+1)) (c x : RealZeroSum n)
    (H : Disjoint (tiedSpan (orderRow s) (tiedIndices (orderRow s) x))
      (tiedSpan (orderRow t) (tiedIndices (orderRow t) (x-c)))) :
    LinearIndependent ℝ (fun i : ↥(active (pairRows s t) (pairLevels t c) x) => pairRows s t i.val) := by
  let e := activeSumChart s t c x
  apply (linearIndependent_equiv e).mp
  have hs := (orderRow_independent s).comp (fun i : ↥(tiedIndices (orderRow s) x) => i.val) Subtype.val_injective
  have ht := (orderRow_independent t).comp (fun i : ↥(tiedIndices (orderRow t) (x-c)) => i.val) Subtype.val_injective
  have Q : Disjoint (Submodule.span ℝ (range (fun i : ↥(tiedIndices (orderRow s) x) => orderRow s i.val)))
      (Submodule.span ℝ (range (fun i : ↥(tiedIndices (orderRow t) (x-c)) => orderRow t i.val))) := by
    have E (a : Fin n → RealZeroSum n →ₗ[ℝ] ℝ) (U : Finset (Fin n)) :
        range (fun i : ↥U => a i.val) = a '' (U : Set (Fin n)) := by
      ext y
      exact ⟨fun ⟨i,hi⟩ => ⟨i.val,i.property,hi⟩,fun ⟨i,hi,hy⟩ => ⟨⟨i,hi⟩,hy⟩⟩
    rw [E,E]
    exact H
  have K := LinearIndependent.sum_type hs ht Q
  convert K using 1
  funext i
  cases i <;> rfl

#print axioms active_pair_independent
end KiwiLean.Speyer.Structure.Cells
