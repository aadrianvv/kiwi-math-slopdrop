import KiwiLean.Wave5_7.Parent
import KiwiLean.Wave5_7.WheelFinish

namespace KiwiLean.Wave5_7
open SimpleGraph Finset
open scoped Classical

abbrev WheelBagIndex (d : ℕ) := Fin (8*d) ⊕ (Fin (8*d) × Fin d)

def finPred {n : ℕ} (i : Fin n) : Fin n := ⟨i.val-1, by have := i.isLt; omega⟩

def wbRoot {d : ℕ} (hd : 0 < d) : WheelBagIndex d := .inl ⟨0, by omega⟩

def wbParent {d : ℕ} : WheelBagIndex d → WheelBagIndex d
  | .inl i => .inl (finPred i)
  | .inr (i,q) => if h : q.val+1 < d then .inr (i,⟨q.val+1,h⟩) else .inl i

def wbRank {d : ℕ} : WheelBagIndex d → ℕ
  | .inl i => i.val
  | .inr (_,q) => 8*d + (d-q.val)

theorem wb_rank {d : ℕ} (hd : 0 < d) (t : WheelBagIndex d) (h : t ≠ wbRoot hd) :
    wbRank (wbParent t) < wbRank t := by
  rcases t with i | ⟨i,q⟩
  · have hv : i.val ≠ 0 := fun h0 => h (congrArg Sum.inl (Fin.ext h0))
    change i.val-1 < i.val
    omega
  · simp only [wbParent]
    split <;> simp only [wbRank] <;> have := i.isLt <;> have := q.isLt <;> omega

def wbTree {d : ℕ} (hd : 0 < d) : SimpleGraph (WheelBagIndex d) :=
  parentTree (wbRoot hd) wbParent wbRank (wb_rank hd)

noncomputable def wbBag {d : ℕ} (hd : 0 < d) : WheelBagIndex d → Finset (WheelV d)
  | .inl i => {hub d,rimVertex hd ⟨0,by omega⟩,rimVertex hd i,rimVertex hd (finPred i)}
  | .inr (i,q) => {hub d,spoke i q,spoke i (finPred q)}

theorem wb_bag_size {d : ℕ} (hd : 0 < d) (t : WheelBagIndex d) : (wbBag hd t).card ≤ 4 := by
  rcases t with i | ⟨i,q⟩
  all_goals
    simp only [wbBag]
    repeat' (apply (Finset.card_insert_le _ _).trans; apply Nat.succ_le_succ)
    simp

theorem wb_hub_mem {d : ℕ} (hd : 0 < d) (t : WheelBagIndex d) : hub d ∈ wbBag hd t := by
  cases t with
  | inl i => simp [wbBag]
  | inr p => obtain ⟨i,q⟩ := p; simp [wbBag]

theorem wb_mem_base {d : ℕ} (hd : 0 < d) (i j : Fin (8*d)) (q : Fin d) :
    spoke j q ∈ wbBag hd (.inl i) ↔ q.val+1 = d ∧ (j.val = 0 ∨ j = i ∨ j = finPred i) := by
  have H (k : Fin (8*d)) : (spoke j q = rimVertex hd k) ↔ j = k ∧ q.val+1 = d := by
    simp only [rimVertex,spoke,Sum.inr.injEq,Prod.mk.injEq]
    rw [Fin.ext_iff (a:=q)]
    change j = k ∧ q.val = d-1 ↔ _
    have := q.isLt
    omega
  simp only [wbBag,mem_insert,mem_singleton,H,show spoke j q ≠ hub d from Sum.inr_ne_inl,false_or]
  rw [Fin.ext_iff (a:=j) (b:=⟨0,by omega⟩)]
  tauto

theorem wb_mem_arm {d : ℕ} (hd : 0 < d) (i j : Fin (8*d)) (p q : Fin d) :
    spoke j q ∈ wbBag hd (.inr (i,p)) ↔ j = i ∧ (q = p ∨ q = finPred p) := by
  simp only [wbBag,mem_insert,mem_singleton,spoke,hub,Sum.inr_ne_inl,false_or,Sum.inr.injEq,Prod.mk.injEq]
  tauto

theorem wb_covers {d : ℕ} (hd : 0 < d) (v : WheelV d) : ∃ t, v ∈ wbBag hd t := by
  rcases v with u | ⟨i,q⟩
  · cases u; exact ⟨wbRoot hd, wb_hub_mem hd _⟩
  · exact ⟨.inr (i,q),(wb_mem_arm hd i i q q).mpr ⟨rfl,Or.inl rfl⟩⟩

theorem wb_covers_edge {d : ℕ} (hd : 0 < d) {v w : WheelV d}
    (h : (wheel d).Adj v w) : ∃ t, v ∈ wbBag hd t ∧ w ∈ wbBag hd t := by
  have step {a b : WheelV d} (e : WheelStep d a b) :
      ∃ t, a ∈ wbBag hd t ∧ b ∈ wbBag hd t := by
    cases e with
    | start i q _ =>
      exact ⟨.inr (i,q), wb_hub_mem hd _, (wb_mem_arm hd i i q q).mpr ⟨rfl,Or.inl rfl⟩⟩
    | radial i q r h =>
      have he : q = finPred r := Fin.ext (by change q.val = r.val-1; omega)
      exact ⟨.inr (i,r),(wb_mem_arm hd i i r q).mpr ⟨rfl,Or.inr he⟩,
        (wb_mem_arm hd i i r r).mpr ⟨rfl,Or.inl rfl⟩⟩
    | rim i j q hq h =>
      unfold rimAdj at h
      have base (i j : Fin (8*d)) (h : i = finPred j ∨ i.val = 0) :
          spoke i q ∈ wbBag hd (.inl j) ∧ spoke j q ∈ wbBag hd (.inl j) :=
        ⟨(wb_mem_base hd j i q).mpr ⟨hq,h.elim (fun h => Or.inr (Or.inr h)) Or.inl⟩,
         (wb_mem_base hd j j q).mpr ⟨hq,Or.inr (Or.inl rfl)⟩⟩
      rcases h with h | h | h | h
      · exact ⟨.inl j,base i j (Or.inl (Fin.ext (by change i.val = j.val-1; omega)))⟩
      · exact ⟨.inl i,(base j i (Or.inl (Fin.ext (by change j.val = i.val-1; omega)))).symm⟩
      · exact ⟨.inl j,base i j (Or.inr h.1)⟩
      · exact ⟨.inl i,(base j i (Or.inr h.1)).symm⟩
  rcases h with h | h
  · exact step h
  · obtain ⟨t,ht,ht'⟩ := step h
    exact ⟨t,ht',ht⟩


theorem wb_occurrence {d : ℕ} (hd : 0 < d) (x : WheelV d) :
    ((wbTree hd).induce {t | x ∈ wbBag hd t}).Preconnected := by
  rcases x with u | ⟨j,q⟩
  · cases u
    change ((wbTree hd).induce {t | hub d ∈ wbBag hd t}).Preconnected
    apply parentTree_induce_connected _ _ _ _ _ (wbRoot hd) (show wbRoot hd ∈ {t | hub d ∈ wbBag hd t} from wb_hub_mem hd (wbRoot hd))
    intro t _ hn
    exact ⟨hn,wb_hub_mem hd _⟩
  · change ((wbTree hd).induce {t | spoke j q ∈ wbBag hd t}).Preconnected
    by_cases hq : q.val+1 = d
    · have ha : spoke j q ∈ wbBag hd (.inl j) :=
        (wb_mem_base hd j j q).mpr ⟨hq,Or.inr (Or.inl rfl)⟩
      apply parentTree_induce_connected _ _ _ _ _ (.inl j) ha
      intro t ht hn
      change spoke j q ∈ wbBag hd t at ht
      change t ≠ wbRoot hd ∧ spoke j q ∈ wbBag hd (wbParent t)
      rcases t with i | ⟨i,p⟩
      · have hij : i ≠ j := fun h => hn (congrArg Sum.inl h)
        have h0 : i.val ≠ 0 := by
          intro h
          have hi : finPred i = i := Fin.ext (by change i.val-1 = i.val; omega)
          rcases ((wb_mem_base hd i j q).mp ht).2 with hJ | hJ | hJ
          · exact hij (Fin.ext (h.trans hJ.symm))
          · exact hij hJ.symm
          · exact hij (hJ.trans hi).symm
        refine ⟨fun h => h0 (congrArg Fin.val (Sum.inl.inj h)), ?_⟩
        apply (wb_mem_base hd (finPred i) j q).mpr
        refine ⟨hq,?_⟩
        rcases ((wb_mem_base hd i j q).mp ht).2 with hJ | hJ | hJ
        · exact Or.inl hJ
        · exact (hij hJ.symm).elim
        · exact Or.inr (Or.inl hJ)
      · obtain ⟨hJ,hp⟩ := (wb_mem_arm hd i j p q).mp ht
        subst i
        have hP : p = q := by
          rcases hp with hp | hp
          · exact hp.symm
          · apply Fin.ext
            have hh := congrArg Fin.val hp
            change q.val = p.val-1 at hh
            have := p.isLt
            omega
        subst p
        refine ⟨Sum.inr_ne_inl,?_⟩
        simpa [wbParent,show ¬ q.val+1 < d by omega] using ha
    · let r : Fin d := ⟨q.val+1, by have := q.isLt; omega⟩
      have hqr : q = finPred r := Fin.ext (by change q.val = q.val+1-1; omega)
      have ha : spoke j q ∈ wbBag hd (.inr (j,r)) :=
        (wb_mem_arm hd j j r q).mpr ⟨rfl,Or.inr hqr⟩
      apply parentTree_induce_connected _ _ _ _ _ (.inr (j,r)) ha
      intro t ht hn
      change spoke j q ∈ wbBag hd t at ht
      change t ≠ wbRoot hd ∧ spoke j q ∈ wbBag hd (wbParent t)
      rcases t with i | ⟨i,p⟩
      · exact (hq ((wb_mem_base hd i j q).mp ht).1).elim
      · refine ⟨Sum.inr_ne_inl,?_⟩
        obtain ⟨hJ,hp⟩ := (wb_mem_arm hd i j p q).mp ht
        subst i
        have hpq : p = q := by
          rcases hp with h | h
          · exact h.symm
          · have hh := congrArg Fin.val h
            change q.val = p.val-1 at hh
            by_cases hP : p.val = 0
            · exact Fin.ext (by omega)
            · have hpR : p = r := Fin.ext (by change p.val = q.val+1; omega)
              exact (hn (congrArg (fun p => Sum.inr (j,p)) hpR)).elim
        subst p
        have hr : q.val+1 < d := r.isLt
        simpa [wbParent,hr,r] using ha

theorem wb_isTree {d : ℕ} (hd : 0 < d) : (wbTree hd).IsTree :=
  parentTree_isTree _ _ _ _

#print axioms wb_occurrence
end KiwiLean.Wave5_7
