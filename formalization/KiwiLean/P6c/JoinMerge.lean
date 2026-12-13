import KiwiLean.P6c.JoinSlots

/-! The exact interleaving statements, for a center block C and exceptional leaves X. -/
namespace KiwiLean.P6c.Join
open Finset KiwiLean.P6a
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [PartialOrder V] [DecidableEq V]

/-- up i means center i is on top of its neighbors. -/
def Aligned (C : Finset V) (up : ↥C → Prop) : Prop :=
  ∀ (i : ↥C) (j : ↥(Cᶜ)), (i.val < j.val → ¬ up i) ∧ (j.val < i.val → up i)

def Covers (C : Finset V) (X : Finset ↥(Cᶜ)) : Prop :=
  ∀ (i : ↥C) (j : ↥(Cᶜ)), j ∉ X → i.val < j.val ∨ j.val < i.val

def Full (C : Finset V) : Prop :=
  ∀ (i : ↥C) (j : ↥(Cᶜ)), i.val < j.val ∨ j.val < i.val

def Canonical (C : Finset V) (up : ↥C → Prop) (w : Rk V) : Prop :=
  ∀ (i : ↥C) (j : ↥(Cᶜ)), w.val j.val < w.val i.val ↔ up i

theorem at_neighbor {C : Finset V} {up : ↥C → Prop}
    (al : Aligned C up) (w : Rk V) (i : ↥C) (j : ↥(Cᶜ))
    (h : i.val < j.val ∨ j.val < i.val) : w.val j.val < w.val i.val ↔ up i := by
  rcases h with h | h
  · exact iff_of_false (not_lt_of_ge (w.property h).le) ((al i j).1 h)
  · exact iff_of_true (w.property h) ((al i j).2 h)

theorem canonical_ext {C : Finset V} {up : ↥C → Prop} {w v : Rk V}
    (hw : Canonical C up w) (hv : Canonical C up v) (h : blocks C w = blocks C v) :
    w = v :=
  blocks_ext C h (fun i j ↦ (hw i j).trans (hv i j).symm)

omit [PartialOrder V] [DecidableEq V] in
private theorem priorityRank (p : V → ℕ) :
    ∃ e : V ≃ Fin (Fintype.card V), ∀ a b, p a < p b → e a < e b := by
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

theorem realization {C : Finset V} {up : ↥C → Prop} {X : Finset ↥(Cᶜ)}
    (al : Aligned C up) (cv : Covers C X) (lt : X.card < Fintype.card ↥(Cᶜ))
    (e : Rk ↥C) (f : Rk ↥(Cᶜ)) :
    ∃ w : Rk V, blocks C w = (e,f) ∧ Canonical C up w := by
  obtain ⟨j₀,h₀⟩ : ∃ j : ↥(Cᶜ), j ∉ X := by
    by_contra! h
    have hsub : univ ⊆ X := fun j _ ↦ h j
    exact (not_le_of_gt lt) (by simpa only [card_univ] using card_le_card hsub)
  have sep (a b : ↥C) (ha : ¬up a) (hb : up b) : a < b := by
    have h₁ := (cv a j₀ h₀).resolve_right (fun h ↦ ha ((al a j₀).2 h))
    have h₂ := (cv b j₀ h₀).resolve_left (fun h ↦ (al b j₀).1 h hb)
    exact h₁.trans h₂
  let r := Fintype.card ↥C
  let n := Fintype.card ↥(Cᶜ)
  let k (v : V) :=
    if h : v ∈ C then
      if up ⟨v,h⟩ then r+n+(e.val ⟨v,h⟩).val else (e.val ⟨v,h⟩).val
    else r+(f.val ⟨v,mem_compl.mpr h⟩).val
  have kc (a : ↥C) : k a.val =
      if up a then r+n+(e.val a).val else (e.val a).val := by simp [k,a.property]
  have kl (a : ↥(Cᶜ)) : k a.val = r+(f.val a).val := by
    simp [k,mem_compl.mp a.property]
  have ec (a b : ↥C) (h : e.val a < e.val b) : k a.val < k b.val := by
    rw [kc,kc]
    have ha : (e.val a).val < r := (e.val a).isLt
    have he : (e.val a).val < (e.val b).val := h
    by_cases ua : up a
    · have ub : up b := by
        by_contra ub
        exact lt_asymm h (e.property (sep b a ub ua))
      rw [ite_eq_left ua,ite_eq_left ub]
      omega
    · rw [ite_eq_right ua]
      split <;> omega
  have el (a b : ↥(Cᶜ)) (h : f.val a < f.val b) : k a.val < k b.val := by
    rw [kl,kl]
    exact Nat.add_lt_add_left h _
  have x (a : ↥C) (b : ↥(Cᶜ)) :
      (up a → k b.val < k a.val) ∧ (¬up a → k a.val < k b.val) := by
    rw [kl,kc]
    have ha : (e.val a).val < r := (e.val a).isLt
    have hb : (f.val b).val < n := (f.val b).isLt
    exact ⟨fun h ↦ by rw [ite_eq_left h]; omega, fun h ↦ by rw [ite_eq_right h]; omega⟩
  obtain ⟨g,hg⟩ := priorityRank k
  have mono : StrictMono g := by
    intro a b hab
    apply hg
    by_cases ha : a ∈ C
    · by_cases hb : b ∈ C
      · exact ec ⟨a,ha⟩ ⟨b,hb⟩ (e.property hab)
      · exact (x ⟨a,ha⟩ ⟨b,mem_compl.mpr hb⟩).2 ((al ⟨a,ha⟩ ⟨b,mem_compl.mpr hb⟩).1 hab)
    · by_cases hb : b ∈ C
      · exact (x ⟨b,hb⟩ ⟨a,mem_compl.mpr ha⟩).1 ((al ⟨b,hb⟩ ⟨a,mem_compl.mpr ha⟩).2 hab)
      · exact el ⟨a,mem_compl.mpr ha⟩ ⟨b,mem_compl.mpr hb⟩ (f.property hab)
  let w : Rk V := ⟨g,mono⟩
  refine ⟨w,Prod.ext ?_ ?_,?_⟩
  · exact (rk_ext_of_imp (w := e) (v := part C w)
      (fun a b h ↦ (part_lt C w a b).mpr (hg _ _ (ec a b h)))).symm
  · exact (rk_ext_of_imp (w := f) (v := part Cᶜ w)
      (fun a b h ↦ (part_lt Cᶜ w a b).mpr (hg _ _ (el a b h)))).symm
  · intro a b
    exact ⟨fun h ↦ by
      by_contra hu
      exact lt_asymm h (hg _ _ ((x a b).2 hu)), fun hu ↦ hg _ _ ((x a b).1 hu)⟩

theorem full_product {C : Finset V} {up : ↥C → Prop} {X : Finset ↥(Cᶜ)}
    (al : Aligned C up) (cv : Covers C X) (lt : X.card < Fintype.card ↥(Cᶜ))
    (full : Full C) : extensions V = extensions ↥C * extensions ↥(Cᶜ) := by
  have canonical (w : Rk V) : Canonical C up w := fun i j ↦ at_neighbor al w i j (full i j)
  have hb : Function.Bijective (blocks C) := by
    refine ⟨fun w v h ↦ canonical_ext (canonical w) (canonical v) h, ?_⟩
    rintro ⟨e,f⟩
    obtain ⟨w,hw,_⟩ := realization al cv lt e f
    exact ⟨w,hw⟩
  simpa only [Fintype.card_prod,card_rk] using Fintype.card_of_bijective hb

/-- Count only exceptional leaves preceding a center. Other cross signs are fixed. -/
def cut (C : Finset V) (X : Finset ↥(Cᶜ)) (w : Rk V) (a : ↥C) :=
  X.filter (fun b ↦ w.val b.val < w.val a.val)

def code (C : Finset V) (X : Finset ↥(Cᶜ)) (w : Rk V) (a : ↥C) : Fin (X.card + 1) :=
  ⟨(cut C X w a).card, Nat.lt_succ_of_le (card_filter_le _ _)⟩

private theorem cut_subset {C : Finset V} {X : Finset ↥(Cᶜ)} {w v : Rk V}
    (hl : part Cᶜ w = part Cᶜ v) (he : code C X w = code C X v)
    (a : ↥C) : cut C X w a ⊆ cut C X v a := by
  intro b hb
  obtain ⟨hx,hw⟩ := mem_filter.mp hb
  by_contra hn
  have hge : v.val a.val ≤ v.val b.val :=
    le_of_not_gt (fun h ↦ hn (mem_filter.mpr ⟨hx,h⟩))
  have sub : cut C X v a ⊆ cut C X w a := by
    intro d hd
    obtain ⟨hdx,hv⟩ := mem_filter.mp hd
    have hdb := (part_lt Cᶜ v d b).mpr (hv.trans_le hge)
    rw [← hl] at hdb
    exact mem_filter.mpr ⟨hdx, ((part_lt Cᶜ w d b).mp hdb).trans hw⟩
  have eq : (cut C X w a).card = (cut C X v a).card :=
    congrArg Fin.val (congrFun he a)
  exact hn ((eq_of_subset_of_card_le sub eq.le).symm ▸ hb)

theorem code_ext {C : Finset V} {X : Finset ↥(Cᶜ)} {up : ↥C → Prop}
    (al : Aligned C up) (cv : Covers C X) {w v : Rk V}
    (h : blocks C w = blocks C v) (he : code C X w = code C X v) : w = v := by
  have hl : part Cᶜ w = part Cᶜ v := congrArg Prod.snd h
  apply blocks_ext C h
  intro a b
  by_cases hx : b ∈ X
  · have eq := Finset.Subset.antisymm (cut_subset hl he a) (cut_subset hl.symm he.symm a)
    simpa [cut,hx] using (show b ∈ cut C X w a ↔ b ∈ cut C X v a by rw [eq])
  · exact (at_neighbor al w a b (cv a b hx)).trans (at_neighbor al v a b (cv a b hx)).symm

theorem interleaving_bound {C : Finset V} {X : Finset ↥(Cᶜ)} {up : ↥C → Prop}
    (al : Aligned C up) (cv : Covers C X) (p : Rk ↥C × Rk ↥(Cᶜ)) :
    Fintype.card {w : Rk V // blocks C w = p} ≤ (X.card+1)^C.card := by
  let f (w : {w : Rk V // blocks C w = p}) := code C X w.val
  have hi : Function.Injective f := fun w v h ↦
    Subtype.ext (code_ext al cv (w.property.trans v.property.symm) h)
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective f hi

end
end KiwiLean.P6c.Join
