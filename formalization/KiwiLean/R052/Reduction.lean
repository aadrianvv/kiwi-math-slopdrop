module

public import Mathlib.Data.Nat.Choose.Bounds
public import KiwiLean.R052.Split

@[expose] public section

/-! R052. Ramsey extraction and induction on the polynomial growth exponent.
The ambient set P stays fixed in the induction. In particular every new hull
is still tested against all the original points. -/
open Finset
namespace KiwiLean.R052
variable {α : Type*} [DecidableEq α] {P : Finset α} {q : ℕ} (H : Hull P q)

/-- All subsets are closed in P. For convex hulls this gives both convex
independence and absence of further ambient points. -/
def EmptyOn (S : Finset α) := ∀ T ⊆ S, H.cl T ⊆ T

theorem empty_of_unoccupied {X : Finset α} (size : q < X.card)
    (h : ∀ S ⊆ X, S.card = q → (H.cl S).card = q) (xp : X ⊆ P) :
    EmptyOn H X := by
  intro T ht y hy
  by_contra hn
  obtain ⟨B,hb,hc,hm⟩ := H.small T y hy
  have sub : B ⊆ X.erase y := fun x hx => mem_erase.mpr
    ⟨fun e => hn (e ▸ hb hx),ht (hb hx)⟩
  have lo : q ≤ (X.erase y).card :=
    le_trans (show q ≤ X.card - 1 by omega) (pred_card_le_card_erase ..)
  obtain ⟨S,bs,sx,sc⟩ := exists_subsuperset_card_eq sub hc lo
  have s := sx.trans (erase_subset ..)
  have eq := eq_of_subset_of_card_le (H.ext (s.trans xp)) ((h S s sc).trans sc.symm).le
  exact notMem_erase y X (sx (eq.symm ▸ (H.mono bs hm)))

theorem growth_forces_holes (α : Type*) [DecidableEq α] (q n : ℕ) (hq : 4 ≤ q)
    (r C : ℕ) :
    ∃ N : ℕ, ∀ {P : Finset α} (H : Hull P q), Pencil H → CanSplit H →
      ∀ X ⊆ P, N ≤ X.card → Growth H X r C → ∃ S ⊆ P, S.card = n ∧ EmptyOn H S := by
  classical
  induction r generalizing C with
  | zero =>
    refine ⟨C+1, fun H _ _ X xp hx g => ?_⟩
    have := (card_le_card (H.ext xp)).trans (g X Subset.rfl (card_pos.mp (by omega)))
    simp only [pow_zero,mul_one] at this
    omega
  | succ r ih =>
    obtain ⟨m,step⟩ := ih (q*(q*C*(q+2)^r))
    let l := q+2*m
    let M := max (max n (q+1)) (blockSize q m)
    obtain ⟨N,hN⟩ := uniform_ramsey α (C*l^(r+1)) l M
    refine ⟨N+1, fun {P} H pen sp X xp hx g => ?_⟩
    have bound (T) (ht : T ⊆ X) (hl : T.card ≤ l) : (H.cl T).card ≤ C*l^(r+1) := by
      by_cases h : T.Nonempty
      · exact le_trans (g T ht h) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _))
      · obtain ⟨x,hx'⟩ := card_pos.mp (show 0 < X.card by omega)
        rw [not_nonempty_iff_eq_empty.mp h]
        apply le_trans (card_le_card (H.mono (empty_subset ({x} : Finset α))))
        apply le_trans (g _ (singleton_subset_iff.mpr hx') (singleton_nonempty x))
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by rw [card_singleton]; unfold l; omega) _)
    obtain ⟨U,ux,hu,u⟩ := hN X (by omega) _ bound
    have up := ux.trans xp
    unfold M at hu
    by_cases occ : Occupied H U
    · obtain ⟨F,A,hf,hs,Y,hy,cy,sep⟩ :=
        rich_of_occupied H pen sp hq up occ (show blockSize q m ≤ U.card by omega)
      have yp : Y ⊆ P := fun y h => ((mem_escaped H).mp (hy h)).1
      exact step H pen sp Y yp cy.ge (growth_drop H (X := U)
        (fun S h => g S (h.trans ux)) u hf hs hy sep (by unfold l; omega))
    · unfold Occupied at occ
      push Not at occ
      obtain ⟨B,hb,bc,be⟩ := occ
      have eq := eq_of_subset_of_card_le (H.ext (hb.trans up))
        (card_le_card (show H.cl B ⊆ B from fun y hy => be y hy))
      have empty := empty_of_unoccupied H (show q < U.card by omega)
        (fun S hs sc => by
          have e := u _ hs _ hb (sc.trans bc.symm) (by unfold l; omega)
          dsimp only at e
          rw [e,← eq,bc]) up
      obtain ⟨S,hs,hc⟩ := exists_subset_card_eq (show n ≤ U.card by omega)
      exact ⟨S,hs.trans up,hc,fun T ht => empty T (ht.trans hs)⟩

theorem growth_of_cap (big : q ≤ P.card) {C : ℕ}
    (cap : ∀ T ⊆ P, T.card = q → (H.cl T).card ≤ C) : Growth H P q C := by
  intro S hs pos
  by_cases large : q ≤ S.card
  · have sub : H.cl S ⊆ (S.powersetCard q).biUnion H.cl := by
      intro y hy
      obtain ⟨B,hb,hc,hm⟩ := H.small S y hy
      obtain ⟨T,bt,ts,tc⟩ := exists_subsuperset_card_eq hb hc large
      exact mem_biUnion.mpr ⟨T,mem_powersetCard.mpr ⟨ts,tc⟩,H.mono bt hm⟩
    calc
      _ ≤ _ := card_le_card sub
      _ ≤ _ := card_biUnion_le
      _ ≤ ∑ _T ∈ S.powersetCard q, C := sum_le_sum (fun T ht =>
        cap T ((mem_powersetCard.mp ht).1.trans hs) (mem_powersetCard.mp ht).2)
      _ = C * S.card.choose q := by simp [Nat.mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left C (Nat.choose_le_pow ..)
  · obtain ⟨T,st,tp,tc⟩ := exists_subsuperset_card_eq hs (by omega : S.card ≤ q) big
    exact (card_le_card (H.mono st)).trans ((cap T tp tc).trans
      (Nat.le_mul_of_pos_right _ (pow_pos (card_pos.mpr pos) _)))

theorem abstract_holes (α : Type*) [DecidableEq α] (q n C : ℕ) (hq : 4 ≤ q) :
    ∃ N : ℕ, ∀ P : Finset α, N ≤ P.card → ∀ H : Hull P q, Pencil H → CanSplit H →
      (∀ T ⊆ P, T.card = q → (H.cl T).card ≤ C) → ∃ S ⊆ P, S.card = n ∧ EmptyOn H S := by
  obtain ⟨N,hN⟩ := growth_forces_holes α q n hq q C
  refine ⟨max q N, fun P h H pen sp cap => ?_⟩
  exact hN H pen sp P Subset.rfl (max_le_iff.mp h).2 (growth_of_cap H (max_le_iff.mp h).1 cap)

#print axioms abstract_holes
end KiwiLean.R052
