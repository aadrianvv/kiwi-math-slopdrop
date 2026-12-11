import KiwiLean.AuditD7.SeedSound
import KiwiLean.AuditD7.Choices
import Mathlib.Tactic.Ring

namespace KiwiLean.AuditD7

set_option maxHeartbeats 1500000

def Copies (L : ℕ) : Option (Fin 5) → Type
  | none => Fin 2
  | some _ => Fin L

instance (L : ℕ) (i : Option (Fin 5)) : DecidableEq (Copies L i) := by
  cases i <;> exact inferInstanceAs (DecidableEq (Fin _))

instance (L : ℕ) (i : Option (Fin 5)) : Fintype (Copies L i) := by
  cases i <;> exact inferInstanceAs (Fintype (Fin _))

abbrev Col (L : ℕ) := Sigma (Copies L)

def typeIndex : Option (Fin 5) → Fin 6
  | none => 5
  | some i => i.castSucc

theorem typeIndex_injective : Function.Injective typeIndex := by
  intro i j h
  cases i <;> cases j
  · rfl
  · rename_i j
    have hh : 5 = j.val := congrArg (fun z : Fin 6 => z.val) h
    have hj := j.isLt
    omega
  · rename_i i
    have hh : i.val = 5 := congrArg (fun z : Fin 6 => z.val) h
    have hi := i.isLt
    omega
  · exact congrArg some (Fin.castSucc_injective _ h)

def colTy {L : ℕ} (c : Col L) : Fin 6 := typeIndex c.1

def encodeCode (L : ℕ) : LabelCode L ≃ (∀ i, Option (Copies L i)) where
  toFun p i := match i with
    | none => p.2
    | some j => p.1 j
  invFun f := (fun j => f (some j), f none)
  left_inv _ := rfl
  right_inv _ := by funext i; cases i <;> rfl

noncomputable def colRep (L : ℕ) :
    LabelCode L ≃ {C : Finset (Col L) // ChoiceSet C} :=
  (encodeCode L).trans choiceEquiv

def mat (L : ℕ) : Matrix (Fin 15) (Col L) ℤ :=
  Matrix.of (fun i j => seed i (colTy j))

def IsNonzeroMinor {m c R : Type*} [CommRing R] (M : Matrix m c R)
    (A : Finset m) (B : Finset c) : Prop :=
  ∃ (er : Fin A.card ≃ A) (ec : Fin A.card ≃ B),
    Matrix.det (fun i j => M (er i) (ec j)) ≠ 0

def IsMinor {L : ℕ} (A : Finset (Fin 15)) (B : Finset (Col L)) : Prop :=
  IsNonzeroMinor (mat L) A B

theorem minor_choice {L : ℕ} {A : Finset (Fin 15)} {B : Finset (Col L)}
    (hm : IsMinor A B) : ChoiceSet B := by
  obtain ⟨er, ec, h⟩ := hm
  intro u hu v hv he
  by_contra hn
  apply h
  apply Matrix.det_zero_of_column_eq (i := ec.symm ⟨u,hu⟩) (j := ec.symm ⟨v,hv⟩)
  · intro h'
    exact hn (congrArg Subtype.val (ec.symm.injective h'))
  · intro i
    simp [mat, colTy, he]

theorem minor_card_eq {L : ℕ} {A : Finset (Fin 15)} {B : Finset (Col L)}
    (hm : IsMinor A B) : A.card = B.card := by
  obtain ⟨_, ec, _⟩ := hm
  simpa using Fintype.card_congr ec

theorem minor_iff_seedDet {L : ℕ} (A : Finset (Fin 15)) (B : Finset (Col L))
    (er : Fin A.card ≃ A) (ec : Fin A.card ≃ B) :
    IsMinor A B ↔
      Matrix.det (fun i j => seed (er i) (colTy (L := L) (ec j))) ≠ 0 := by
  constructor
  · rintro ⟨ar, ac, h⟩
    let M : Matrix (Fin A.card) (Fin A.card) ℤ :=
      Matrix.of (fun i j => seed (ar i) (colTy (L := L) (ac j)))
    have hh := Matrix.abs_det_submatrix_equiv_equiv (er.trans ar.symm) (ec.trans ac.symm) M
    change M.det ≠ 0 at h
    rw [← abs_ne_zero, ← hh] at h
    have hm : M.submatrix (er.trans ar.symm) (ec.trans ac.symm) =
        Matrix.of (fun i j => seed (er i) (colTy (L := L) (ec j))) := by
      ext i j
      change seed (ar ((er.trans ar.symm) i)) (colTy (L := L) (ac ((ec.trans ac.symm) j))) =
        seed (er i) (colTy (L := L) (ec j))
      simp
    rw [hm, abs_ne_zero] at h
    exact h
  · exact fun h => ⟨er, ec, h⟩

noncomputable def colTypeEquiv {L : ℕ} (B : Finset (Col L)) (h : ChoiceSet B) :
    B ≃ B.image colTy :=
  Equiv.ofBijective
    (fun c => ⟨colTy c.val, Finset.mem_image_of_mem colTy c.property⟩)
    ⟨by
      intro c d hcd
      exact Subtype.ext (h c.val c.property d.val d.property
        (typeIndex_injective (congrArg Subtype.val hcd))), by
      intro j
      obtain ⟨c, hc, he⟩ := Finset.mem_image.mp j.property
      exact ⟨⟨c,hc⟩, Subtype.ext he⟩⟩

theorem encoded_minor {L : ℕ} (A : Finset (Fin 15)) (B : Finset (Col L))
    (h : ChoiceSet B) (hsize : (B.image colTy).card = A.card) :
    IsMinor A B ↔
      Matrix.det (fun i j => seed (A.orderEmbOfFin rfl i)
        ((B.image colTy).orderEmbOfFin hsize j)) ≠ 0 := by
  let er := (A.orderIsoOfFin (rfl : A.card = A.card)).toEquiv
  let et := ((B.image colTy).orderIsoOfFin hsize).toEquiv
  let ec := et.trans (colTypeEquiv B h).symm
  have hc : ∀ j, colTy (L := L) (ec j).val = (et j).val := by
    intro j
    exact congrArg Subtype.val ((colTypeEquiv B h).apply_symm_apply (et j))
  have hh := minor_iff_seedDet A B er ec
  simp only [hc] at hh
  exact hh

theorem seed_det_eq (s : Finset (Fin 15)) {n : ℕ} (h : s.card = n) (hn : n ≤ 6) :
    detOfRowList n s.sort =
      Matrix.det (fun i j : Fin n => seed (s.orderEmbOfFin h i) (Fin.castLE hn j)) := by
  let M : Matrix (Fin n) (Fin n) ℤ :=
    Matrix.of (fun i j => seed (s.sort[i.val]?.getD 0)
      ⟨j.val % 6, Nat.mod_lt _ (by decide)⟩)
  change detRec n M = _
  rw [detRec_eq n M]
  apply congrArg Matrix.det
  ext i j
  change seed (s.sort[i.val]?.getD 0) _ = seed (s.orderEmbOfFin h i) _
  have hi : i.val < s.sort.length := by simp [h]
  rw [getElem?_pos (s.sort (· ≤ ·)) i.val hi, Option.getD_some, Finset.orderEmbOfFin_apply]
  congr 1
  apply Fin.ext
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le j.isLt hn)

#print axioms encoded_minor
#print axioms seed_det_eq

theorem encoded_minorAt {L : ℕ} (A : Finset (Fin 15)) (B : Finset (Col L))
    (h : ChoiceSet B) {n : ℕ} (ha : A.card = n) (hb : (B.image colTy).card = n) :
    IsMinor A B ↔
      Matrix.det (fun i j => seed (A.orderEmbOfFin ha i)
        ((B.image colTy).orderEmbOfFin hb j)) ≠ 0 := by
  let ar := (A.orderIsoOfFin ha).toEquiv
  let ct := ((B.image colTy).orderIsoOfFin hb).toEquiv
  let e := finCongr ha
  let er := e.trans ar
  let ec := (e.trans ct).trans (colTypeEquiv B h).symm
  have hc : ∀ j, colTy (L := L) (ec j).val = (ct (e j)).val := by
    intro j
    exact congrArg Subtype.val ((colTypeEquiv B h).apply_symm_apply (ct (e j)))
  let M : Matrix (Fin n) (Fin n) ℤ :=
    Matrix.of (fun i j => seed (ar i) (ct j))
  have hh := minor_iff_seedDet A B er ec
  simp only [hc] at hh
  change IsMinor A B ↔ (M.submatrix e e).det ≠ 0 at hh
  rw [Matrix.det_submatrix_equiv_self] at hh
  exact hh

#print axioms encoded_minorAt
end KiwiLean.AuditD7
