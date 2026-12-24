import KiwiLean.R411.LimitedSignals

/-! # Stopping at the first open zero interval

Only the portion before this gap is needed. The maximal length of a
strictly alternating run before x is the nondecreasing piece index for
the eventual saturated jet.
-/
noncomputable section
namespace KiwiLean.R411.Collar
open Set

variable {f : ℝ → ℝ} {a b L l s t x y : ℝ} {m : ℕ}

theorem Signal.extend (h : Signal f s x m) (hx : x ≤ y) : Signal f s y m := by
  obtain ⟨u,hu,ho,hs⟩ := h
  exact ⟨u,fun i hi => (hu i hi).trans_le hx,ho,hs⟩

theorem Signal.push (h : Signal f s x m) (ht : t ∈ Ioo x y) (hs : 0 < s*(-1)^m*f t) :
    Signal f s y (m+1) := by
  obtain ⟨u,hu,ho,hv⟩ := h
  let v (i : ℕ) := if i < m then u i else t
  refine ⟨v,?_,?_,?_⟩
  · intro i _
    unfold v
    split
    · exact (hu i ‹_›).trans (ht.1.trans ht.2)
    · exact ht.2
  · intro i hi
    rw [show v i = u i from ite_eq_left (by omega)]
    unfold v
    split
    · exact ho _ ‹_›
    · exact (hu _ (by omega)).trans ht.1
  · intro i hi
    unfold v
    split
    · exact hv _ ‹_›
    · rwa [show i = m by omega]

theorem Limited.gap (h : Limited f L) (hf : Continuous f) (hb : b ≤ L)
    (hz : ∀ t ≥ L, f t = 0) :
    ∃ l ∈ Icc b L, (∃ ε > 0, ∀ t ∈ Icc l (l+ε), f t = 0) ∧
      ∀ x ∈ Ico b l, ∃ y > x, ∀ t ∈ Ioo x y, f t ≠ 0 := by
  let S := {x : ℝ | b ≤ x ∧ ∃ y > x, ∀ t ∈ Ioo x y, f t = 0}
  have hm : L ∈ S := ⟨hb,L+1,by linarith,fun t ht => hz t ht.1.le⟩
  have hn : S.Nonempty := ⟨_,hm⟩
  have hd : BddBelow S := ⟨b,fun _ h => h.1⟩
  let l := sInf S
  have hl : l ∈ Icc b L := ⟨le_csInf hn (fun _ h => h.1),csInf_le hd hm⟩
  have he : l ∈ S := by
    rcases hl.2.eq_or_lt with he|he
    · rwa [he]
    have hh (t : ℝ) (ht : l < t) : ∃ u ∈ Ioo l t, f u = 0 := by
      obtain ⟨x,hx,hx'⟩ := exists_lt_of_csInf_lt hn ht
      have hv : l ≤ x := csInf_le hd hx
      obtain ⟨y,hy,hy'⟩ := hx.2
      obtain ⟨u,hu,hu'⟩ := exists_between (lt_min hx' hy)
      exact ⟨u,⟨hv.trans_lt hu,(lt_min_iff.mp hu').1⟩,hy' _ ⟨hu,(lt_min_iff.mp hu').2⟩⟩
    refine ⟨hl.1,?_⟩
    rcases h.trichotomy he with ⟨t,ht,hu⟩|⟨t,ht,hu⟩|h₀
    · obtain ⟨u,hu',hv⟩ := hh _ ht
      exact False.elim ((hu u hu').ne' hv)
    · obtain ⟨u,hu',hv⟩ := hh _ ht
      exact False.elim ((hu u hu').ne hv)
    · exact h₀
  refine ⟨l,hl,?_,?_⟩
  · obtain ⟨y,hy,hy'⟩ := he.2
    have hh : EqOn f (fun _ => 0) (Ioo l y) := fun t ht => hy' t ht
    have hu := hh.closure hf continuous_const
    rw [closure_Ioo hy.ne] at hu
    exact ⟨y-l,sub_pos.mpr hy,fun t ht => hu (by rwa [add_sub_cancel] at ht)⟩
  · intro x hx
    rcases h.trichotomy (hx.2.trans_le hl.2) with ⟨t,ht,hu⟩|⟨t,ht,hu⟩|h₀
    · exact ⟨t,ht,fun u hu' => (hu u hu').ne'⟩
    · exact ⟨t,ht,fun u hu' => (hu u hu').ne⟩
    · exact False.elim (hx.2.not_ge (csInf_le hd (show x ∈ S from ⟨hx.1,h₀⟩)))

theorem Limited.partition (h : Limited f L) (hb : ∀ t ≤ b, 0 < f t) (hl : l ∈ Icc b L) :
    ∃ J : ℝ → ℕ, MonotoneOn J (Icc b l) ∧ Signal f 1 l (J l+1) ∧
      ∀ x ∈ Icc b l, ∀ y ∈ Icc b l, J x = J y →
        ∀ t ∈ Ioo x y, 0 ≤ (-1:ℝ)^(J x)*f t := by
  classical
  obtain ⟨M,hM⟩ := h
  let J (x : ℝ) := Nat.findGreatest (fun m => Signal f 1 x (m+1)) M
  have hs (x : ℝ) (hx : x ∈ Icc b l) : Signal f 1 x (J x+1) := by
    apply Nat.findGreatest_spec (P := fun m => Signal f 1 x (m+1)) (Nat.zero_le M)
    exact ⟨fun _ => b-1,fun _ _ => by linarith [hx.1],fun _ h => by omega,
      fun i hi => by rw [show i = 0 by omega,pow_zero,one_mul,one_mul]; exact hb _ (by linarith)⟩
  refine ⟨J,?_,hs _ (right_mem_Icc.mpr hl.1),?_⟩
  · intro x hx y _ hxy
    exact Nat.le_findGreatest (Nat.findGreatest_le (P := fun m => Signal f 1 x (m+1)) M)
      ((hs _ hx).extend hxy)
  intro x hx y hy he t ht
  by_contra! h'
  have hu := (hs _ hx).push ht (by rw [one_mul,pow_succ]; linarith only [h'])
  have ht' := hM 0 1 (by simp) _ (by
    simp only [sub_zero]
    exact hu.extend (hy.2.trans hl.2))
  have hv : J x + 1 ≤ J y := Nat.le_findGreatest (by omega) hu
  omega

#print axioms Limited.gap
#print axioms Limited.partition
end KiwiLean.R411.Collar
