import KiwiLean.R399.Certificates

/-!
# R399 §5: three local improvement rules

A maximal certificate first forbids excessive crossings. One may then
charge an uncovered row as a separated insertion; for a far pair agreeing
on S one may append a new small probe. Every insertion is allowed to
propagate to A as well.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R399

variable {V C : Type*} [Fintype V] [LinearOrder V]
  {row : V → V → Prop} {P : Finset V → V → C}
  {A S T : Finset V} {a b k H q w : ℕ}

theorem Certificate.damped_of_maximal (h : Certificate row P q k H w A S T)
    (hs : S ⊆ A) (ha : 4*q ≤ A.card)
    (hsym : ∀ u v, row u v = row v u) (ht : TraceBound row a) (hr : Refiner row P b)
    (hk : 1 ≤ k) (hw : (a*(8*k^2))^2 < 2^w)
    (hmax : ∀ U, Certificate row P q k H w (A ∪ U) (S ∪ U) T → U ⊆ S) :
    Damped row (P A) S k H := by
  obtain ⟨_,c,F,n,hc,hF,hsep,hp,hcost⟩ := h
  have large (U : Finset V) : (A ∪ U).card < 4*q → (S ∪ U).card ≤ T.card :=
    fun h => ((ha.trans (card_le_card subset_union_left)).not_gt h).elim
  have grow (U : Finset V) : reps (P A) ⊆ reps (P (A ∪ U)) :=
    reps_mono (hr.refine subset_union_left)
  have credit (U : Finset V) : c*H ≤ (labels (P (A ∪ U))).card :=
    hc.trans (labels_le_of_refines (hr.refine subset_union_left))
  -- Rule 1: a crossing pays for itself by increasing the label count.
  have crossings (u : V) : (mixedParts row (P A) (labels (P A)) u).card ≤ H := by
    by_contra! hu
    obtain ⟨p,hp'⟩ := card_pos.mp ((Nat.zero_le _).trans_lt hu)
    obtain ⟨_,x,y,hx,hy,hd⟩ := mem_mixedParts.mp hp'
    have hsplit : (labels (P A)).card + (mixedParts row (P A) (labels (P A)) u).card ≤
        (labels (P (A ∪ {u}))).card :=
      split_charge (hr.refine subset_union_left)
        (fun _ _ h => hr.agree h _ (mem_union_right _ (mem_singleton_self _)))
    have hcross : (c+1)*H ≤ (labels (P (A ∪ {u}))).card := by
      rw [Nat.succ_mul]
      exact (Nat.add_le_add hc hu.le).trans hsplit
    have huS : u ∈ S := by
      apply hmax {u} _ (mem_singleton_self _)
      refine ⟨large _,c+1,F,n,hcross,hF.trans subset_union_left,hsep.mono (grow _),
        hp.mono (grow _) subset_union_left,?_⟩
      have hh := card_union_le S {u}
      rw [card_singleton] at hh
      omega
    exact hd (hr.agree (hx.trans hy.symm) _ (hs huS))
  have miss (u v : V) : mismatch row (P A) u v ≤
      (disagree row (reps (P A)) u v).card + 2*H := by
    have := mismatch_le_reps hsym (P A) u v
    have hu := crossings u
    have hv := crossings v
    omega
  constructor
  · -- Rule 2: insert a new row far from every previous such row.
    intro u
    by_contra! hfar
    have hu : u ∉ S := by
      intro h
      have hh := hfar u h
      rw [mismatch_self] at hh
      omega
    have hdist : ∀ v ∈ F, 2*k^2 < (disagree row (reps (P A)) u v).card := by
      intro v hv
      have := hfar v (hF hv)
      have := miss u v
      omega
    apply hu
    apply hmax {u} _ (mem_singleton_self _)
    refine ⟨large _,c,insert u F,n,credit _,insert_subset (mem_union_right _ (mem_singleton_self _))
      (hF.trans subset_union_left),(hsep.insert_row hdist).mono (grow _),
      hp.mono (grow _) subset_union_left,?_⟩
    rw [card_insert_of_notMem (fun h => hu (hF h))]
    have hh := card_union_le S {u}
    rw [card_singleton] at hh
    omega
  · -- Rule 3: sample among disagreements on the current representatives.
    intro u v he
    by_contra! hfar
    have hd : 8*k^2 ≤ (disagree row (reps (P A)) u v).card := by
      have := miss u v
      omega
    obtain ⟨Z,hZ,hz⟩ := exists_subset_card_eq hd
    have hz' : Z.Nonempty := card_pos.mp (by rw [hz]; exact Nat.mul_pos (by decide : 0 < 8) (Nat.pow_pos hk))
    have hsub : Z ⊆ reps (P A) := fun _ h => ((mem_disagree _).mp (hZ h)).1
    have hdiff : ∀ z ∈ Z, row u z ≠ row v z := fun _ h => ((mem_disagree _).mp (hZ h)).2
    obtain ⟨W,hprobe,hcard⟩ := exists_probe (h := 4*k^2) ht hz' (by omega) (by rwa [hz])
    have hWS : W ⊆ S := by
      apply hmax W
      have hnext := hp.snoc (show S ⊆ S ∪ W from subset_union_left) hsub hz hdiff hcard
        hprobe subset_union_right he
      refine ⟨large _,c,F,n+1,credit _,hF.trans subset_union_left,hsep.mono (grow _),
        hnext.mono (grow _) Subset.rfl,?_⟩
      rw [Nat.succ_mul]
      have := card_union_le S W
      omega
    have hfull : Z ⊆ disagree row Z u v := fun z h =>
      (mem_disagree _).mpr ⟨h,hdiff z h⟩
    exact hprobe.2 u v (le_trans (by omega) (card_le_card hfull)) fun z h => he z (hWS h)

end KiwiLean.R399
