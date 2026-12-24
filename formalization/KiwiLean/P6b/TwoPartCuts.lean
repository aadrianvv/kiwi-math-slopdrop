import KiwiLean.P6b.TwoPartWeave

/-! Every feasible interior cut for a single isolate gives a distinct
placement of the whole isolate chain. The other cuts are clamped on
the appropriate side, so nesting follows from transitivity alone. -/
namespace KiwiLean.P6b.TwoPart
open KiwiLean.P6a Finset
open scoped Classical
noncomputable section

variable {V X : Type} {q : ℕ}

def shiftCut (p : Fin q → ℕ) (i : Fin q) (r : ℕ) (j : Fin q) : ℕ :=
  if j < i then min (p j) r else if i < j then max (p j) r else r

@[simp] theorem shiftCut_self (p : Fin q → ℕ) (i : Fin q) (r : ℕ) :
    shiftCut p i r i = r := by simp [shiftCut]

theorem shiftCut_mono {p : Fin q → ℕ} (hp : Monotone p) (i : Fin q) (r : ℕ) :
    Monotone (shiftCut p i r) := by
  intro j k hjk
  have H := hp hjk
  unfold shiftCut
  split_ifs <;> omega

theorem shiftCut_pair {p : Fin q → ℕ} {n : ℕ} (hp : Monotone p)
    (hb : ∀ i, p i = 0 ∨ p i = n) {i j : Fin q} {r s : ℕ}
    (hr : 0 < r) (hs : s < n) (h : shiftCut p i r = shiftCut p j s) : j ≤ i := by
  by_contra! hlt
  have h₁ := congrFun h i
  have h₂ := congrFun h j
  rw [shiftCut_self,shiftCut,ite_eq_left hlt] at h₁
  rw [shiftCut_self,shiftCut,ite_eq_right hlt.not_gt,ite_eq_left hlt] at h₂
  have H := hp hlt.le
  rcases hb i with hi|hi <;> omega

def codeCut (p : Fin q → ℕ) : Option (Fin q × ℕ) → Fin q → ℕ
  | none => p
  | some (i,r) => shiftCut p i r

def Interior (n : ℕ) : Option (Fin q × ℕ) → Prop
  | none => True
  | some (_,r) => 0 < r ∧ r < n

theorem codeCut_unique {p : Fin q → ℕ} {n : ℕ} (hp : Monotone p)
    (hb : ∀ i, p i = 0 ∨ p i = n) {a b : Option (Fin q × ℕ)}
    (ha : Interior n a) (hc : Interior n b)
    (h : codeCut p a = codeCut p b) : a = b := by
  rcases a with _|⟨i,r⟩ <;> rcases b with _|⟨j,s⟩
  · rfl
  · have H : p j = s := (congrFun h j).trans (shiftCut_self p j s)
    exact (show False by
      change 0 < s ∧ s < n at hc
      rcases hb j with hj|hj <;> omega).elim
  · have H : p i = r := (congrFun h.symm i).trans (shiftCut_self p i r)
    exact (show False by
      change 0 < r ∧ r < n at ha
      rcases hb i with hi|hi <;> omega).elim
  · change shiftCut p i r = shiftCut p j s at h
    change 0 < r ∧ r < n at ha
    change 0 < s ∧ s < n at hc
    have hij := le_antisymm (shiftCut_pair hp hb hc.1 ha.2 h.symm)
      (shiftCut_pair hp hb ha.1 hc.2 h)
    subst j
    have hrs : r = s := by simpa only [shiftCut_self] using congrFun h i
    rw [hrs]

variable [Fintype X] [PartialOrder V]

def Early (e : X ⊕ Fin q ≃ V) (i : Fin q) : Prop :=
  ∀ x, ¬ baseMap e x < returned e i

def Separated (e : X ⊕ Fin q ≃ V) : Prop :=
  ∀ i, Early e i ∨ ∀ x, ¬ returned e i < baseMap e x

def defaultCut (e : X ⊕ Fin q ≃ V) (i : Fin q) : ℕ :=
  if Early e i then 0 else Fintype.card X

theorem default_extreme (e : X ⊕ Fin q ≃ V) (i : Fin q) :
    defaultCut e i = 0 ∨ defaultCut e i = Fintype.card X := by
  unfold defaultCut
  split <;> simp

theorem default_order (e : X ⊕ Fin q ≃ V) (hi : StrictMono (returned e)) (hs : Separated e)
    {t : X → ℕ} (ht : CoreOrder e t) : CutOrder e t (defaultCut e) := by
  constructor
  · intro i j hij
    have H : Early e j → Early e i := fun h x hx ↦ h x (hx.trans_le (hi.monotone hij))
    unfold defaultCut
    split_ifs <;> first | exact le_rfl | exact Nat.zero_le _ | tauto
  · intro i
    unfold defaultCut
    by_cases h : Early e i
    · rw [ite_eq_left h]
      exact ⟨Nat.zero_le _,fun x hx ↦ (h x hx).elim,fun _ _ ↦ Nat.zero_le _⟩
    · rw [ite_eq_right h]
      exact ⟨le_rfl,fun x _ ↦ ht.bound x,fun x hx ↦ ((hs i).resolve_left h x hx).elim⟩

theorem shift_order (e : X ⊕ Fin q ≃ V) (hi : StrictMono (returned e))
    {t : X → ℕ} {p : Fin q → ℕ} (hp : CutOrder e t p) {i : Fin q} {r : ℕ}
    (hr : ValidCut e t i r) : CutOrder e t (shiftCut p i r) := by
  refine ⟨shiftCut_mono hp.mono i r,?_⟩
  intro j
  rcases lt_trichotomy j i with h|h|h
  · rw [shiftCut,ite_eq_left h]
    exact ⟨(min_le_left _ _).trans (hp.cut j).1,
      fun x hx ↦ lt_min ((hp.cut j).2.1 x hx) (hr.2.1 x (hx.trans (hi h))),
      fun x hx ↦ (min_le_left _ _).trans ((hp.cut j).2.2 x hx)⟩
  · subst j
    rw [shiftCut_self]
    exact hr
  · rw [shiftCut,ite_eq_right h.not_gt,ite_eq_left h]
    exact ⟨max_le (hp.cut j).1 hr.1,
      fun x hx ↦ ((hp.cut j).2.1 x hx).trans_le (le_max_left _ _),
      fun x hx ↦ max_le ((hp.cut j).2.2 x hx) (hr.2.2 x ((hi h).trans hx))⟩

#print axioms codeCut_unique
#print axioms default_order
#print axioms shift_order
end
end KiwiLean.P6b.TwoPart
