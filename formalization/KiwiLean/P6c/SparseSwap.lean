import KiwiLean.P6a.Poset
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

/-! A rank-swap injection for the sparse comparison bound of Fishburn and Trotter. -/
namespace KiwiLean.P6c
open Finset
noncomputable section

variable {V : Type} [PartialOrder V]

private def swapped [DecidableEq V] {R : Type} (w : V → R) (a b : V) : V → R :=
  w ∘ Equiv.swap a b

omit [PartialOrder V] in
private theorem swapped_left [DecidableEq V] {R : Type} (w : V → R) (a b : V) :
    swapped w a b a = w b := by simp [swapped]

omit [PartialOrder V] in
private theorem swapped_right [DecidableEq V] {R : Type} (w : V → R) (a b : V) :
    swapped w a b b = w a := by simp [swapped]

omit [PartialOrder V] in
private theorem swapped_other [DecidableEq V] {R : Type} (w : V → R) (a b c : V)
    (h₁ : c ≠ a) (h₂ : c ≠ b) : swapped w a b c = w c := by
  simp [swapped,Equiv.swap_apply_of_ne_of_ne h₁ h₂]

/-- At most one ordered comparable pair can be swapped to repair a ranking. -/
private theorem swap_repair_unique [DecidableEq V] {R : Type} [LinearOrder R]
    (w : V → R) {a b c d : V} (hab : a < b) (hcd : c < d)
    (h₁ : StrictMono (swapped w a b)) (h₂ : StrictMono (swapped w c d)) :
    (a,b) = (c,d) := by
  have inv₁ : w b < w a := by
    simpa only [swapped_left,swapped_right] using h₁ hab
  have inv₂ : w d < w c := by
    simpa only [swapped_left,swapped_right] using h₂ hcd
  by_cases hac : a=c
  · subst c
    by_cases hbd : b=d
    · subst d
      rfl
    · have hbd' : w b < w d := by
        simpa only [swapped_left,swapped_other w a b d hcd.ne.symm (Ne.symm hbd)] using h₁ hcd
      have hdb' : w d < w b := by
        simpa only [swapped_left,swapped_other w a d b hab.ne.symm hbd] using h₂ hab
      exact False.elim (lt_asymm hbd' hdb')
  · by_cases hbd : b=d
    · subst d
      have hca' : w c < w a := by
        simpa only [swapped_right,swapped_other w a b c (Ne.symm hac) hcd.ne] using h₁ hcd
      have hac' : w a < w c := by
        simpa only [swapped_right,swapped_other w c b a hac hab.ne] using h₂ hab
      exact False.elim (lt_asymm hca' hac')
    · by_cases had : a=d
      · subst d
        have hcb : c ≠ b := (hcd.trans hab).ne
        have hcb' : w c < w b := by
          simpa only [swapped_left,swapped_other w a b c (Ne.symm hac) hcb] using h₁ hcd
        exact False.elim (lt_asymm hcb' (inv₁.trans inv₂))
      · by_cases hbc : b=c
        · subst c
          have hda' : w a < w d := by
            simpa only [swapped_right,swapped_other w a b d (Ne.symm had) (Ne.symm hbd)] using h₁ hcd
          exact False.elim (lt_asymm hda' (inv₂.trans inv₁))
        · have hcd' : w c < w d := by
            simpa only [swapped_other w a b c (Ne.symm hac) (Ne.symm hbc),
              swapped_other w a b d (Ne.symm had) (Ne.symm hbd)] using h₁ hcd
          exact False.elim (lt_asymm hcd' inv₂)

variable [Fintype V] [DecidableEq V]

private abbrev Rank := V ≃ Fin (Fintype.card V)
private abbrev GoodRank := {e : Rank (V := V) // StrictMono e}
private abbrev CompPair := {p : V × V // p.1 < p.2}
local instance : Fintype (GoodRank (V := V)) := Fintype.ofFinite _
local instance : Fintype (CompPair (V := V)) := Fintype.ofFinite _

private def mark (e : Rank (V := V)) : Option (CompPair (V := V)) → Rank (V := V)
  | none => e
  | some p => (Equiv.swap p.val.1 p.val.2).trans e

private theorem mark_involutive (p : Option (CompPair (V := V))) :
    Function.Involutive (fun e : Rank (V := V) ↦ mark e p) := by
  intro e
  cases p with
  | none => rfl
  | some p =>
    ext x
    simp [mark]

private theorem mark_some_apply (e : Rank (V := V)) (p : CompPair (V := V)) :
    ⇑(mark e (some p)) = swapped e p.val.1 p.val.2 := rfl

private theorem marker_unique (e : Rank (V := V)) (p q : Option (CompPair (V := V)))
    (hp : StrictMono (mark e p)) (hq : StrictMono (mark e q)) : p=q := by
  cases p with
  | none =>
    cases q with
    | none => rfl
    | some q =>
      rw [mark_some_apply] at hq
      have H : e q.val.2 < e q.val.1 := by
        simpa only [swapped_left,swapped_right] using hq q.property
      exact False.elim (lt_asymm (hp q.property) H)
  | some p =>
    cases q with
    | none =>
      rw [mark_some_apply] at hp
      have H : e p.val.2 < e p.val.1 := by
        simpa only [swapped_left,swapped_right] using hp p.property
      exact False.elim (lt_asymm (hq p.property) H)
    | some q =>
      rw [mark_some_apply] at hp hq
      exact congrArg some (Subtype.ext (swap_repair_unique e p.property q.property hp hq))

private def markedRank (x : GoodRank (V := V) × Option (CompPair (V := V))) : Rank (V := V) :=
  mark x.1.val x.2

private theorem markedRank_injective : Function.Injective (markedRank (V := V)) := by
  rintro ⟨e,p⟩ ⟨f,q⟩ h
  change mark e.val p = mark f.val q at h
  have he : StrictMono (mark (mark e.val p) p) := by simpa only [mark_involutive p e.val] using e.property
  have hf : StrictMono (mark (mark e.val p) q) := by rw [h]; simpa only [mark_involutive q f.val] using f.property
  obtain rfl := marker_unique (mark e.val p) p q he hf
  have hv := (mark_involutive p).injective h
  exact Prod.ext (Subtype.ext hv) rfl


private theorem goodRank_card : Fintype.card (GoodRank (V := V)) = KiwiLean.P6a.extensions V := by
  classical
  let n := Fintype.card V
  let S := (KiwiLean.P6a.orders V (n-1)).filter Function.Injective
  change Fintype.card (GoodRank (V := V)) = S.card
  rw [← Fintype.card_coe]
  let f (e : GoodRank (V := V)) : S :=
    ⟨fun x ↦ (e.val x).val,by
      apply Finset.mem_filter.mpr
      refine ⟨KiwiLean.P6a.mem_orders.mpr ⟨?_,fun x ↦ Nat.le_sub_one_of_lt (e.val x).isLt⟩,?_⟩
      · exact fun _ _ h ↦ e.property.monotone h
      · intro x y h
        exact e.val.injective (Fin.ext h)⟩
  have hf : Function.Injective f := by
    intro e g h
    apply Subtype.ext
    ext x
    exact congrFun (congrArg Subtype.val h) x
  have hs : Function.Surjective f := by
    intro w
    have H := Finset.mem_filter.mp w.property
    obtain ⟨hm,hk⟩ := KiwiLean.P6a.mem_orders.mp H.1
    let g (x : V) : Fin n := ⟨w.val x,by
      have h := hk x
      have hn : 0 < n := by let _ : Nonempty V := ⟨x⟩; exact Fintype.card_pos
      omega⟩
    have hgi : Function.Injective g := fun _ _ h ↦ H.2 (congrArg Fin.val h)
    have hgb : Function.Bijective g := (Fintype.bijective_iff_injective_and_card g).mpr
      ⟨hgi,by simp [n]⟩
    let e := Equiv.ofBijective g hgb
    refine ⟨⟨e,?_⟩,?_⟩
    · intro a b hab
      exact lt_of_le_of_ne (hm hab.le) (fun h ↦ hab.ne (H.2 (congrArg Fin.val h)))
    · exact Subtype.ext rfl
  exact Fintype.card_congr (Equiv.ofBijective f ⟨hf,hs⟩)

theorem rankExtension_card :
    Nat.card {e : V ≃ Fin (Fintype.card V) // StrictMono e} = KiwiLean.P6a.extensions V := by
  rw [Nat.card_eq_fintype_card (α := GoodRank (V := V))]
  exact goodRank_card

/-- Number of comparable unordered pairs, counted once with the smaller
element first. -/
def comparisonCount (V : Type) [Fintype V] [PartialOrder V] : ℕ :=
  Fintype.card {p : V × V // p.1 < p.2}

/-- The exact universal sparse comparison bound, in the repo's P6a
extension convention. There is no restriction on the number of comparisons. -/
theorem sparse_comparison_bound :
    KiwiLean.P6a.extensions V * (comparisonCount V + 1) ≤ (Fintype.card V).factorial := by
  classical
  have H := Fintype.card_le_of_injective _ (markedRank_injective (V := V))
  rw [Fintype.card_prod,Fintype.card_option,goodRank_card,
    Fintype.card_equiv (Fintype.equivFin V)] at H
  exact H


#print axioms sparse_comparison_bound

omit [PartialOrder V] [DecidableEq V] in
private theorem priorityRank (p : V → ℕ) :
    ∃ e : Rank (V := V), ∀ a b, p a < p b → e a < e b := by
  classical
  let n := Fintype.card V
  let i : V ≃ Fin n := Fintype.equivFin V
  let key (v : V) := p v*n+(i v).val
  have hkey : ∀ {a b}, p a < p b → key a < key b := by
    intro a b hab
    have H := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hab)
    rw [Nat.succ_mul] at H
    have hi := (i a).isLt
    dsimp [key]
    omega
  have hki : Function.Injective key := by
    intro a b h
    rcases lt_trichotomy (p a) (p b) with h₁ | h₁ | h₁
    · exact False.elim ((hkey h₁).ne h)
    · apply i.injective
      apply Fin.ext
      change p a*n+(i a).val = p b*n+(i b).val at h
      rw [h₁] at h
      omega
    · exact False.elim ((hkey h₁).ne h.symm)
  let _ : LinearOrder V := LinearOrder.lift' key hki
  let J : V ≃o Fin n := (Fintype.orderIsoFinOfCardEq V rfl).symm
  exact ⟨J.toEquiv,fun a b h ↦ J.lt_iff_lt.mpr (show key a < key b from hkey h)⟩

private theorem comparison_bound_lt_of_no_repair (e : Rank (V := V))
    (h : ∀ p : Option (CompPair (V := V)), ¬StrictMono (mark e p)) :
    KiwiLean.P6a.extensions V * (comparisonCount V + 1) < (Fintype.card V).factorial := by
  classical
  have hn : ¬ Function.Surjective (markedRank (V := V)) := by
    intro hs
    obtain ⟨⟨f,p⟩,hp⟩ := hs e
    change mark f.val p = e at hp
    have H : mark e p = f.val := hp ▸ mark_involutive p f.val
    exact h p (H ▸ f.property)
  have H := Fintype.card_lt_of_injective_not_surjective _ (markedRank_injective (V := V)) hn
  rw [Fintype.card_prod,Fintype.card_option,goodRank_card,
    Fintype.card_equiv (Fintype.equivFin V)] at H
  exact H

omit [Fintype V] in
private theorem repair_must_hit {R : Type} [LinearOrder R] (e : V → R) {a b x y : V}
    (hab : a < b) (hba : e b < e a) (h : StrictMono (swapped e x y)) :
    a = x ∨ a = y ∨ b = x ∨ b = y := by
  by_contra hn
  push Not at hn
  have H := h hab
  rw [swapped_other e x y a hn.1 hn.2.1,swapped_other e x y b hn.2.2.1 hn.2.2.2] at H
  exact lt_asymm hba H

/-- A three-element chain prevents equality in the sparse comparison bound. -/
theorem sparse_comparison_strict_of_chain {a b c : V} (hab : a < b) (hbc : b < c) :
    KiwiLean.P6a.extensions V * (comparisonCount V + 1) < (Fintype.card V).factorial := by
  classical
  have hac := hab.trans hbc
  let p (v : V) := if v=b then 0 else if v=c then 1 else if v=a then 2 else 3
  obtain ⟨e,he⟩ := priorityRank p
  have h₁ : e b < e c := he b c (by simp [p,hbc.ne.symm])
  have h₂ : e c < e a := he c a (by simp [p,hab.ne,hbc.ne.symm,hac.ne])
  have hmin (z : V) (hz : z ≠ b) : e b < e z := by
    apply he
    simp [p,hz]
    split <;> try decide
    split <;> decide
  apply comparison_bound_lt_of_no_repair e
  intro o h
  cases o with
  | none => exact lt_asymm (h₁.trans h₂) (h hab)
  | some o =>
    rw [mark_some_apply] at h
    generalize hxdef : o.val.1 = x at h
    generalize hydef : o.val.2 = y at h
    have hxy : x < y := hxdef ▸ hydef ▸ o.property
    change StrictMono (swapped e x y) at h
    have hInv : e y < e x := by simpa only [swapped_left,swapped_right] using h hxy
    by_cases hxb : x=b
    · exact lt_asymm (hmin y (hxb ▸ hxy.ne.symm)) (hxb ▸ hInv)
    · have hyb : y=b := by
        by_contra hyb
        have H := h hab
        rw [swapped_other e x y b (Ne.symm hxb) (Ne.symm hyb)] at H
        by_cases hax : a=x
        · rw [hax,swapped_left] at H
          exact lt_asymm H (hmin y hyb)
        · by_cases hay : a=y
          · rw [hay,swapped_right] at H
            exact lt_asymm H (hmin x hxb)
          · rw [swapped_other e x y a hax hay] at H
            exact lt_asymm H (h₁.trans h₂)
      rw [hyb] at hxy h
      by_cases hxa : x=a
      · rw [hxa] at h
        have H := h hbc
        rw [swapped_right,swapped_other e a b c hac.ne.symm hbc.ne.symm] at H
        exact lt_asymm H h₂
      · by_cases hxc : x=c
        · exact (not_lt_of_gt hbc) (hxc ▸ hxy)
        · have H := h hac
          rw [swapped_other e x b a (Ne.symm hxa) hab.ne,
            swapped_other e x b c (Ne.symm hxc) hbc.ne.symm] at H
          exact lt_asymm H h₂

#print axioms sparse_comparison_strict_of_chain

omit [PartialOrder V] [Fintype V] in
private theorem swapped_comm {R : Type} (e : V → R) (a b : V) :
    swapped e a b = swapped e b a := by rw [swapped,swapped,Equiv.swap_comm]

omit [Fintype V] in
private theorem disjoint_order_forces_cross {R : Type} [LinearOrder R]
    (e : V → R) {a b c d x y : V} (hab : a < b) (hcd : c < d)
    (h₁ : e b < e a) (h₂ : e a < e d) (h₃ : e d < e c)
    (hxy : x < y) (h : StrictMono (swapped e x y)) : c < b := by
  have hac : a ≠ c := (h₂.trans h₃).ne ∘ congrArg e
  have had : a ≠ d := h₂.ne ∘ congrArg e
  have hbc : b ≠ c := (h₁.trans (h₂.trans h₃)).ne ∘ congrArg e
  have hbd : b ≠ d := (h₁.trans h₂).ne ∘ congrArg e
  have hh₁ := repair_must_hit e hab h₁ h
  have hh₂ := repair_must_hit e hcd h₃ h
  have hcases : ((x=a ∧ y=c) ∨ (x=c ∧ y=a)) ∨
      ((x=a ∧ y=d) ∨ (x=d ∧ y=a)) ∨
      ((x=b ∧ y=c) ∨ (x=c ∧ y=b)) ∨
      ((x=b ∧ y=d) ∨ (x=d ∧ y=b)) := by
    have H₁ : ¬ (a=x ∧ c=x) := fun ⟨p,q⟩ ↦ hac (p.trans q.symm)
    have H₂ : ¬ (a=y ∧ c=y) := fun ⟨p,q⟩ ↦ hac (p.trans q.symm)
    have H₃ : ¬ (a=x ∧ d=x) := fun ⟨p,q⟩ ↦ had (p.trans q.symm)
    have H₄ : ¬ (a=y ∧ d=y) := fun ⟨p,q⟩ ↦ had (p.trans q.symm)
    have H₅ : ¬ (b=x ∧ c=x) := fun ⟨p,q⟩ ↦ hbc (p.trans q.symm)
    have H₆ : ¬ (b=y ∧ c=y) := fun ⟨p,q⟩ ↦ hbc (p.trans q.symm)
    have H₇ : ¬ (b=x ∧ d=x) := fun ⟨p,q⟩ ↦ hbd (p.trans q.symm)
    have H₈ : ¬ (b=y ∧ d=y) := fun ⟨p,q⟩ ↦ hbd (p.trans q.symm)
    grind
  have use (u v : V) (huv : (x=u ∧ y=v) ∨ (x=v ∧ y=u)) :
      StrictMono (swapped e u v) := by
    rcases huv with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact h
    · simpa only [swapped_comm e x y] using h
  rcases hcases with H | H | H | H
  · have H' := use a c H hab
    rw [swapped_left,swapped_other e a c b hab.ne.symm hbc] at H'
    exact False.elim (lt_asymm H' (h₁.trans (h₂.trans h₃)))
  · have H' := use a d H hab
    rw [swapped_left,swapped_other e a d b hab.ne.symm hbd] at H'
    exact False.elim (lt_asymm H' (h₁.trans h₂))
  · rcases H with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have H' := h hxy
      rw [swapped_left,swapped_right] at H'
      exact False.elim (lt_asymm H' (h₁.trans (h₂.trans h₃)))
    · exact hxy
  · have H' := use b d H hcd
    rw [swapped_other e b d c hbc.symm hcd.ne,swapped_right] at H'
    exact False.elim (lt_asymm H' (h₁.trans (h₂.trans h₃)))

private theorem disjoint_missing_cross {a b c d : V} (hab : a < b) (hcd : c < d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcb : ¬c < b) :
    KiwiLean.P6a.extensions V * (comparisonCount V + 1) < (Fintype.card V).factorial := by
  classical
  let p (v : V) := if v=b then 0 else if v=a then 1 else if v=d then 2 else 3
  obtain ⟨e,he⟩ := priorityRank p
  have H₁ : e b < e a := he b a (by simp [p,hab.ne])
  have H₂ : e a < e d := he a d (by simp [p,hab.ne,hbd.symm,had.symm])
  have H₃ : e d < e c := he d c (by simp [p,hbd.symm,had.symm,hbc.symm,hac.symm,hcd.ne])
  apply comparison_bound_lt_of_no_repair e
  intro o h
  cases o with
  | none => exact lt_asymm H₁ (h hab)
  | some o =>
    rw [mark_some_apply] at h
    exact hcb (disjoint_order_forces_cross e hab hcd H₁ H₂ H₃ o.property h)

private theorem disjoint_four_comparisons {a b c d : V} (hab : a < b) (hcd : c < d)
    (had : a < d) (hcb : c < b) (hac : a ≠ c) (hbd : b ≠ d) :
    KiwiLean.P6a.extensions V * (comparisonCount V + 1) < (Fintype.card V).factorial := by
  classical
  let p (v : V) := if v=b ∨ v=d then 0 else 1
  obtain ⟨e,he⟩ := priorityRank p
  have H₁ : e b < e a := he b a (by simp [p,hab.ne,had.ne])
  have H₂ : e d < e c := he d c (by simp [p,hcd.ne,hcb.ne])
  have H₃ : e b < e c := he b c (by simp [p,hcd.ne,hcb.ne])
  have H₄ : e d < e a := he d a (by simp [p,hab.ne,had.ne])
  apply comparison_bound_lt_of_no_repair e
  intro o h
  cases o with
  | none => exact lt_asymm H₁ (h hab)
  | some o =>
    rw [mark_some_apply] at h
    generalize hx : o.val.1 = x at h
    generalize hy : o.val.2 = y at h
    have P := repair_must_hit e hab H₁ h
    have Q := repair_must_hit e hcd H₂ h
    have U := repair_must_hit e had H₄ h
    have W := repair_must_hit e hcb H₃ h
    have Ch : ((x=a ∧ y=c) ∨ (x=c ∧ y=a)) ∨
        ((x=b ∧ y=d) ∨ (x=d ∧ y=b)) := by
      have ha := hab.ne
      have hb := had.ne
      have hc := hcb.ne
      have hd := hcd.ne
      grind
    have use (u v : V) (huv : (x=u ∧ y=v) ∨ (x=v ∧ y=u)) :
        StrictMono (swapped e u v) := by
      rcases huv with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact h
      · simpa only [swapped_comm e x y] using h
    rcases Ch with H | H
    · have Z := use a c H hab
      rw [swapped_left,swapped_other e a c b hab.ne.symm hcb.ne.symm] at Z
      exact lt_asymm H₃ Z
    · have Z := use b d H hab
      rw [swapped_other e b d a hab.ne had.ne,swapped_left] at Z
      exact lt_asymm H₄ Z

/-- Two disjoint comparisons prevent equality in the sparse comparison bound. -/
theorem sparse_comparison_strict_of_disjoint {a b c d : V} (hab : a < b) (hcd : c < d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    KiwiLean.P6a.extensions V * (comparisonCount V + 1) < (Fintype.card V).factorial := by
  by_cases hcb : c < b
  · by_cases had' : a < d
    · exact disjoint_four_comparisons hab hcd had' hcb hac hbd
    · exact disjoint_missing_cross hcd hab hac.symm hbc.symm had.symm hbd.symm had'
  · exact disjoint_missing_cross hab hcd hac had hbc hbd hcb

#print axioms sparse_comparison_strict_of_disjoint

/-- The order has no comparisons, or its entire comparability graph is a
star with all comparisons directed the same way. -/
def starComparisons (V : Type) [PartialOrder V] : Prop :=
  (∀ a b : V, ¬ a < b) ∨ ∃ v : V,
    (∀ a b : V, a < b → a=v) ∨ (∀ a b : V, a < b → b=v)

private theorem eq_of_all_repairable
    (h : ∀ e : Rank (V := V), ∃ p : Option (CompPair (V := V)), StrictMono (mark e p)) :
    KiwiLean.P6a.extensions V * (comparisonCount V + 1) = (Fintype.card V).factorial := by
  classical
  have hs : Function.Surjective (markedRank (V := V)) := by
    intro e
    obtain ⟨p,hp⟩ := h e
    exact ⟨(⟨mark e p,hp⟩,p),mark_involutive p e⟩
  have H := Fintype.card_of_bijective ⟨markedRank_injective (V := V),hs⟩
  rw [Fintype.card_prod,Fintype.card_option,goodRank_card,
    Fintype.card_equiv (Fintype.equivFin V)] at H
  exact H

private theorem eq_of_star (h : starComparisons V) :
    KiwiLean.P6a.extensions V * (comparisonCount V + 1) = (Fintype.card V).factorial := by
  classical
  apply eq_of_all_repairable
  intro e
  by_cases he : StrictMono e
  · exact ⟨none,he⟩
  rcases h with h | ⟨v,h|h⟩
  · exact False.elim (he (fun _ _ h' ↦ (h _ _ h').elim))
  · have hn : (univ.filter (fun x : V ↦ v < x)).Nonempty := by
      by_contra hb
      apply he
      intro a b hab
      have ha := h a b hab
      exact False.elim (hb ⟨b,by simp [← ha,hab]⟩)
    obtain ⟨w,hw,hmin⟩ := Finset.exists_min_image _ (fun x : V ↦ e x) hn
    have hvw : v < w := (mem_filter.mp hw).2
    have hInv : e w < e v := by
      by_contra hh
      apply he
      intro a b hab
      have ha := h a b hab
      have H := hmin b (mem_filter.mpr ⟨mem_univ _,ha ▸ hab⟩)
      have Hv : e v ≤ e w := le_of_not_gt hh
      rw [ha]
      exact lt_of_le_of_ne (Hv.trans H) (fun h' ↦ hab.ne (ha ▸ e.injective h'))
    refine ⟨some ⟨(v,w),hvw⟩,?_⟩
    rw [mark_some_apply]
    intro a b hab
    have hEq := h a b hab
    subst a
    rw [swapped_left]
    by_cases hbw : b=w
    · rw [hbw,swapped_right]
      exact hInv
    · rw [swapped_other e v w b hab.ne.symm hbw]
      exact lt_of_le_of_ne (hmin b (by simp [hab]))
        (fun h' ↦ hbw (e.injective h').symm)
  · have hn : (univ.filter (fun x : V ↦ x < v)).Nonempty := by
      by_contra hb
      apply he
      intro a b hab
      have hv := h a b hab
      exact False.elim (hb ⟨a,by simp [← hv,hab]⟩)
    obtain ⟨w,hw,hmax⟩ := Finset.exists_max_image _ (fun x : V ↦ e x) hn
    have hwv : w < v := (mem_filter.mp hw).2
    have hInv : e v < e w := by
      by_contra hh
      apply he
      intro a b hab
      have hv := h a b hab
      have H := hmax a (mem_filter.mpr ⟨mem_univ _,hv ▸ hab⟩)
      have Hv : e w ≤ e v := le_of_not_gt hh
      rw [hv]
      exact lt_of_le_of_ne (H.trans Hv) (fun h' ↦ hab.ne (hv ▸ e.injective h'))
    refine ⟨some ⟨(w,v),hwv⟩,?_⟩
    rw [mark_some_apply]
    intro a b hab
    have hEq := h a b hab
    subst b
    rw [swapped_right]
    by_cases haw : a=w
    · rw [haw,swapped_left]
      exact hInv
    · rw [swapped_other e w v a haw hab.ne]
      exact lt_of_le_of_ne (hmax a (by simp [hab])) (fun h' ↦ haw (e.injective h'))

/-- Equality in the bound occurs exactly for an antichain or an oriented
star of comparisons. Isolated vertices are allowed without restriction. -/
theorem sparse_comparison_eq_iff :
    KiwiLean.P6a.extensions V * (comparisonCount V + 1) = (Fintype.card V).factorial
      ↔ starComparisons V := by
  classical
  refine ⟨fun h ↦ ?_,eq_of_star⟩
  have noChain {a b c : V} (hab : a < b) (hbc : b < c) : False :=
    (ne_of_lt (sparse_comparison_strict_of_chain hab hbc)) h
  have hit {a b c d : V} (hab : a < b) (hcd : c < d) : a=c ∨ b=d := by
    by_contra H
    push Not at H
    have had : a ≠ d := fun he ↦ noChain (he ▸ hcd) hab
    have hbc : b ≠ c := fun he ↦ noChain hab (he ▸ hcd)
    exact (ne_of_lt (sparse_comparison_strict_of_disjoint hab hcd H.1 had hbc H.2)) h
  by_cases han : ∀ a b : V, ¬ a < b
  · exact Or.inl han
  push Not at han
  obtain ⟨a,b,hab⟩ := han
  by_cases hall : ∀ u v : V, u < v → u=a
  · exact Or.inr ⟨a,Or.inl hall⟩
  push Not at hall
  obtain ⟨c,d,hcd,hca⟩ := hall
  have hdb : d=b := (hit hcd hab).resolve_left hca
  refine Or.inr ⟨b,Or.inr ?_⟩
  intro u v huv
  by_contra hvb
  have hua := (hit huv hab).resolve_right hvb
  have huc := (hit huv hcd).resolve_right (fun he ↦ hvb (he.trans hdb))
  exact hca (huc.symm.trans hua)

#print axioms sparse_comparison_eq_iff
end
end KiwiLean.P6c
