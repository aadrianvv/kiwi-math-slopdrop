import KiwiLean.R420.FiniteWallTransfer

namespace KiwiLean.R420.Wall
set_option autoImplicit false

theorem finite_wall_transfer_interval (T : Finset ℝ) (P : ℝ→Prop)
    {a b : ℝ} (ab : a≤b) (ha : a∉T) (hb : b∉T)
    (step : ∀ x y, a≤x → x≤y → y≤b → x∉T → y∉T → (crossings T x y).card≤1 → P x → P y)
    (p : P a) : P b := by
  let Q : ℕ→Prop := fun n => ∀ x y, a≤x → x≤y → y≤b → x∉T → y∉T →
    (crossings T x y).card=n → P x → P y
  have all (n : ℕ) : Q n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x y al le ub hx hy card px
      by_cases small : n≤1
      · exact step x y al le ub hx hy (card ▸ small) px
      let S := crossings T x y
      obtain ⟨s,hs,t,ht,ne⟩ := Finset.one_lt_card.mp
        (show 1<S.card by change 1<(crossings T x y).card; rw [card]; omega)
      have both (u : ℝ) (hu : u∈S) : u∈T ∧ x<u ∧ u<y := Finset.mem_filter.mp hu
      obtain ⟨u,v,hu,hv,uv⟩ : ∃ u v, u∈S ∧ v∈S ∧ u<v := by
        rcases lt_or_gt_of_ne ne with h|h
        · exact ⟨s,t,hs,ht,h⟩
        · exact ⟨t,s,ht,hs,h⟩
      obtain ⟨z,hz,nz⟩ := (Set.Ioo_infinite uv).exists_notMem_finset T
      have xz : x<z := (both u hu).2.1.trans hz.1
      have zy : z<y := hz.2.trans (both v hv).2.2
      have subL : crossings T x z ⊆ S := by
        intro q hq
        have h := Finset.mem_filter.mp hq
        exact Finset.mem_filter.mpr ⟨h.1,h.2.1,h.2.2.trans zy⟩
      have subR : crossings T z y ⊆ S := by
        intro q hq
        have h := Finset.mem_filter.mp hq
        exact Finset.mem_filter.mpr ⟨h.1,xz.trans h.2.1,h.2.2⟩
      have nl : v ∉ crossings T x z := by
        intro h
        exact hz.2.not_gt (Finset.mem_filter.mp h).2.2
      have nr : u ∉ crossings T z y := by
        intro h
        exact hz.1.not_gt (Finset.mem_filter.mp h).2.1
      have ltL : (crossings T x z).card<n := by
        rw [← card]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨subL,fun e => nl (e.symm ▸ hv)⟩)
      have ltR : (crossings T z y).card<n := by
        rw [← card]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨subR,fun e => nr (e.symm ▸ hu)⟩)
      have pz := ih _ ltL x z al xz.le (zy.le.trans ub) hx nz rfl px
      exact ih _ ltR z y (al.trans xz.le) zy.le ub nz hy rfl pz
  exact all _ a b le_rfl ab le_rfl ha hb rfl p


#print axioms finite_wall_transfer_interval
end KiwiLean.R420.Wall
