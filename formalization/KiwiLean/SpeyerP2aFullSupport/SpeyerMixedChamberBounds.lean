module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerMixedNormalPeriod
public import KiwiLean.SpeyerP2aFullSupport.SpeyerRootChart

@[expose] public section

namespace KiwiLean.Speyer.Structure.Cells
open Set
open scoped BigOperators Classical
variable {n : ℕ}

noncomputable def diffRow (i j : Fin (n+1)) : RealZeroSum n →ₗ[ℝ] ℝ where
  toFun x := x.val i - x.val j
  map_add' _ _ := by dsimp; ring
  map_smul' _ _ := by dsimp; ring

noncomputable def orderRow (s : FinOrder (n+1)) (i : Fin n) : RealZeroSum n →ₗ[ℝ] ℝ :=
  diffRow (s i.castSucc) (s i.succ)

noncomputable def pairRows (s t : FinOrder (n+1)) : Fin n ⊕ Fin n → RealZeroSum n →ₗ[ℝ] ℝ :=
  Sum.elim (orderRow s) (orderRow t)

noncomputable def pairLevels (t : FinOrder (n+1)) (c : RealZeroSum n) : Fin n ⊕ Fin n → ℝ :=
  Sum.elim (fun _ => 0) (fun i => orderRow t i c)

theorem coords_antitone_of_adjacent (s : FinOrder (n+1)) (x : RealZeroSum n)
    (hx : ∀ i, 0 ≤ orderRow s i x) : Antitone (fun i => x.val (s i)) := by
  apply (Fin.antitone_iff_succ_le).mpr
  intro i
  exact sub_nonneg.mp (hx i)

theorem pair_bounds_of_inversion (s t : FinOrder (n+1)) (c : RealZeroSum n)
    (i j : Fin (n+1)) (hs : s.symm i < s.symm j) (ht : t.symm j < t.symm i) :
    BddBelow (diffRow i j '' cell (pairRows s t) (pairLevels t c)) ∧
      BddBelow ((-diffRow i j) '' cell (pairRows s t) (pairLevels t c)) := by
  constructor
  · refine ⟨0,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    have H := coords_antitone_of_adjacent s x (fun k => hx (.inl k)) hs.le
    simpa [diffRow,sub_nonneg] using H
  · refine ⟨diffRow j i c,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    have H := coords_antitone_of_adjacent t (x-c) (fun k => by rw [map_sub]; exact sub_nonneg.mpr (hx (.inr k))) ht.le
    simp only [Equiv.apply_symm_apply] at H
    change x.val i - c.val i ≤ x.val j - c.val j at H
    change c.val j-c.val i ≤ -(x.val i-x.val j)
    linarith

theorem order_inversion_of_ne (s t : FinOrder (n+1)) (h : s≠t) :
    ∃ i j, s.symm i < s.symm j ∧ t.symm j < t.symm i := by
  by_contra H
  push Not at H
  let f := s.trans t.symm
  have K : StrictMono f := by
    intro i j hij
    have h' : f i ≤ f j := H (s i) (s j) (by simpa using hij)
    exact lt_of_le_of_ne h' (fun hh => hij.ne (f.injective hh))
  have J : StrictMono f.symm := by
    intro i j h
    by_contra! h'
    have hh := K.monotone h'
    simpa only [Equiv.apply_symm_apply] using (h.not_ge (by simpa only [Equiv.apply_symm_apply] using hh))
  have E (i) : f i = i := le_antisymm
    (by
      have H := J.id_le (f i)
      change f i ≤ f.symm (f i) at H
      rwa [f.symm_apply_apply] at H) (K.id_le i)
  apply h
  apply Equiv.ext
  intro i
  exact t.symm.injective ((E i).trans (t.symm_apply_apply i).symm)

#print axioms pair_bounds_of_inversion
#print axioms order_inversion_of_ne
end KiwiLean.Speyer.Structure.Cells
