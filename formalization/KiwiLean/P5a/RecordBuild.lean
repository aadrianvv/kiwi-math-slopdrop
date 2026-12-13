import KiwiLean.P5a.RecordRow
import KiwiLean.P5a.RecordCostly

/-! Deterministic greedy replay of the packed witness off the small
bad-level event. The loss is additive, allowing direct averaging. -/
namespace KiwiLean.P5a.Replay
open Finset
open scoped Classical
noncomputable section

variable {b K B m r : ℕ} {A : ℝ} {w : Word} {h x : ℤ} {u : List ℤ}

private theorem pick_cap (b K : ℕ) (A : ℝ) (t : Word) :
    (picks b K A t).card ≤ b :=
  (card_le_card (filter_subset _ (used b 0 t))).trans ((used_card b 0 t).le.trans (min_le_left _ _))

/-- The expected loss is measured in units of b·B. Each sparse
level costs ≤b², each bad dense level ≤b·B, and every good dense
level's original count is paid by at least b/8 certified visits. -/
theorem replay (hb : 0 < b) (hu : Request B m h x w u) (hc : ¬Costly b K A m h x r w) :
    ∃ S f, Row b K A h x w S f ∧ S.card ≤ m*b ∧
      b*u.length ≤ m*(b*b) + r*(b*B) + S.card*(8*B) := by
  induction m generalizing h x w u r with
  | zero =>
    have he : u = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro i hi
      have hh := hu.limits i hi
      omega
    refine ⟨_,_,row_nil b K A h x w,by simp,?_⟩
    simp [he]
  | succ m ih =>
    by_cases hd : b ≤ u.count h
    · obtain ⟨p,t,v,rfl,hp,ht,htail⟩ := greedy_cut hu hb hd
      have hx : x + height true p = h := by rw [hp.1]; omega
      have hcap := Nat.mul_le_mul_left b (hu.cap h)
      by_cases hl : LevelBad b K A t
      · have hr : r ≠ 0 := by
          intro he
          subst r
          exact hc (costly_zero _ _ _ _ _ _ _)
        obtain ⟨S,f,hS,hsize,hval⟩ := ih htail (advance_bad hc hp ht hl)
        have hpre := (row_nil b K A h h t).cat (by simp) hS
        obtain ⟨U,l,hU,heq⟩ := hpre
        -- Only the starting point changes when the waiting prefix is prepended.
        have hU' : Row b K A h (x + height true p) (t++v) U l := by
          rwa [hx]
        obtain ⟨V,g,hV,hv,_⟩ := hU'.shift
        rw [card_empty,zero_add] at heq
        refine ⟨V,g,hV,by rw [Nat.succ_mul]; omega,?_⟩
        have hcost : r*(b*B) = (r-1)*(b*B) + b*B := by
          rw [← Nat.succ_mul,show (r-1).succ = r by omega]
        rw [strip_length h u,Nat.mul_add,Nat.succ_mul,hcost,hv,heq]
        omega
      · obtain ⟨S,f,hS,hsize,hval⟩ := ih htail (advance hc hp ht)
        obtain ⟨U,l,hU,heq⟩ := (picks_row b K A h t).cat (fun _ hi ↦ picks_loc hi h) hS
        have hU' : Row b K A h (x + height true p) (t++v) U l := by rwa [hx]
        obtain ⟨V,g,hV,hv,_⟩ := hU'.shift
        have hh : b ≤ 8*(picks b K A t).card := by
          by_contra! hlt
          exact hl ⟨ht.count.ge,hlt⟩
        have he : b*B ≤ (picks b K A t).card * (8*B) := by
          exact (Nat.mul_le_mul_right B hh).trans_eq (by ring)
        refine ⟨V,g,hV,?_,?_⟩
        · have := pick_cap b K A t
          rw [Nat.succ_mul]
          omega
        · rw [strip_length h u,Nat.mul_add,Nat.succ_mul,hv,heq,Nat.add_mul]
          omega
    · obtain ⟨S,f,hS,hsize,hval⟩ := ih hu.skip (skip hc)
      have hh := Nat.mul_le_mul_left b (Nat.le_of_lt (not_le.mp hd))
      refine ⟨S,f,hS.promote,by rw [Nat.succ_mul]; omega,?_⟩
      rw [strip_length h u,Nat.mul_add,Nat.succ_mul]
      omega

#print axioms replay
end
end KiwiLean.P5a.Replay
