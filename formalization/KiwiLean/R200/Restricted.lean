import KiwiLean.R200.PermutationLaw

namespace KiwiLean.R200

open KiwiLean.R209

noncomputable def castPermutation {m n : ℕ} (h : m = n) (σ : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin n) :=
  Equiv.permCongr (finCongr h) σ

theorem commonOrderLength_castPermutation {m n : ℕ} (h : m = n)
    (σ τ : Equiv.Perm (Fin m)) :
    commonOrderLength (castPermutation h σ) (castPermutation h τ) =
      commonOrderLength σ τ := by
  let e := finCongr h
  have hcomp := commonOrderLength_comp_equiv e (castPermutation h σ) (castPermutation h τ)
  have hcomp' : commonOrderLength (fun x => e (σ x)) (fun x => e (τ x)) =
      commonOrderLength (castPermutation h σ) (castPermutation h τ) := by
    simpa only [e, castPermutation, Equiv.permCongr_apply, Function.comp_def,
      Equiv.symm_apply_apply] using hcomp
  have horder : commonOrderLength (fun x => e (σ x)) (fun x => e (τ x)) =
      commonOrderLength σ τ := by
    apply commonOrderLength_congr_codomain
    · intro a b
      exact (Fin.castOrderIso h).lt_iff_lt
    · intro a b
      exact (Fin.castOrderIso h).lt_iff_lt
  exact hcomp'.symm.trans horder

abbrev restrictedKey {p n : ℕ} [Fact p.Prime] (emb : Fin n ↪ Letter (ZMod p)) (d : Draw p) :=
  drawKey d ∘ emb

theorem restrictedKey_injective {p n : ℕ} [Fact p.Prime]
    (emb : Fin n ↪ Letter (ZMod p)) (d : Draw p) :
    Function.Injective (restrictedKey emb d) :=
  (drawKey_injective d).comp emb.injective

noncomputable def restrictedPermutation {p n : ℕ} [Fact p.Prime]
    (emb : Fin n ↪ Letter (ZMod p)) (d : Draw p) : Equiv.Perm (Fin n) :=
  castPermutation (Fintype.card_fin n)
    (keyPermutation (Fintype.equivFin (Fin n)) (restrictedKey emb d) (restrictedKey_injective emb d))

theorem commonOrderLength_restrictedPermutation {p n : ℕ} [Fact p.Prime]
    (emb : Fin n ↪ Letter (ZMod p)) (d e : Draw p) :
    commonOrderLength (restrictedPermutation emb d) (restrictedPermutation emb e) =
      commonOrderLength (restrictedKey emb d) (restrictedKey emb e) := by
  unfold restrictedPermutation
  rw [commonOrderLength_castPermutation]
  exact (commonOrderLength_keyPermutation (Fintype.equivFin (Fin n))
    (restrictedKey emb d) (restrictedKey emb e)
    (restrictedKey_injective emb d) (restrictedKey_injective emb e)).symm

noncomputable def restrictedLaw {p n : ℕ} [Fact p.Prime]
    (emb : Fin n ↪ Letter (ZMod p)) : FinLaw (Equiv.Perm (Fin n)) :=
  mapLaw (uniformLaw (Draw p)) (restrictedPermutation emb)

theorem pairExpectation_restrictedLaw {p n : ℕ} [Fact p.Prime]
    (emb : Fin n ↪ Letter (ZMod p)) :
    pairExpectation (restrictedLaw emb) (fun a b => (commonOrderLength a b : ℝ)) =
      uniformAvg (fun x : Draw p × Draw p =>
        (commonOrderLength (restrictedKey emb x.1) (restrictedKey emb x.2) : ℝ)) := by
  unfold restrictedLaw
  rw [pairExpectation_mapLaw, pairExpectation_uniformLaw]
  apply uniformAvg_congr
  intro x
  exact congrArg (fun n : ℕ => (n : ℝ)) (commonOrderLength_restrictedPermutation emb x.1 x.2)

theorem pairExpectation_restrictedLaw_le {p n : ℕ} [Fact p.Prime]
    (emb : Fin n ↪ Letter (ZMod p)) :
    pairExpectation (restrictedLaw emb) (fun a b => (commonOrderLength a b : ℝ)) ≤
      68 * (p : ℝ) := by
  rw [pairExpectation_restrictedLaw]
  exact uniformRestrictedDrawLCS_le emb

theorem cubeRoot_card_le_pairExpectation_restrictedLaw {p n : ℕ} [Fact p.Prime]
    (emb : Fin n ↪ Letter (ZMod p)) :
    (n : ℝ) ^ (1 / 3 : ℝ) ≤
      pairExpectation (restrictedLaw emb) (fun a b => (commonOrderLength a b : ℝ)) := by
  simpa only [Fintype.card_fin] using cubeRoot_card_le_pairExpectation (restrictedLaw emb)

theorem pairExpectation_restrictedLaw_bounds {p n : ℕ} [Fact p.Prime]
    (emb : Fin n ↪ Letter (ZMod p)) :
    (n : ℝ) ^ (1 / 3 : ℝ) ≤
        pairExpectation (restrictedLaw emb) (fun a b => (commonOrderLength a b : ℝ)) ∧
      pairExpectation (restrictedLaw emb) (fun a b => (commonOrderLength a b : ℝ)) ≤
        68 * (p : ℝ) :=
  ⟨cubeRoot_card_le_pairExpectation_restrictedLaw emb, pairExpectation_restrictedLaw_le emb⟩

end KiwiLean.R200
