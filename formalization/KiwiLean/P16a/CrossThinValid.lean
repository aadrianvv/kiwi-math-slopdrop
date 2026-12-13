module

public import KiwiLean.P16a.CrossPair
public import KiwiLean.P16a.CrossLarge
public import KiwiLean.P16a.CrossSmall

/-! A common thinning step once the logarithmic budgets and the upper
cutoff on every tail of size at least three have been established. -/

@[expose] public section
namespace KiwiLean.P16a.Cross
open Filter Finset Real Tilted
open scoped Nat.Prime

theorem Valid.mono {L D d L' : ℝ} {A B : Finset ℕ}
    (h : Valid L D d L' A) (hs : B ⊆ A) : Valid L D d L' B := by
  have hm {X Y : Finset ℕ} (h : X ⊆ Y) : ∑ p ∈ X, log p ≤ ∑ p ∈ Y, log p :=
    sum_le_sum_of_subset_of_nonneg h (fun p _ _ => log_natCast_nonneg p)
  rcases h with ⟨hl,hd,h⟩|⟨hc,X,Y,rfl,hX,hY⟩
  · exact Or.inl ⟨hl,hd,(hm hs).trans h⟩
  refine Or.inr ⟨hc,B ∩ X,B ∩ Y,?_,(hm inter_subset_right).trans hX,
    (hm inter_subset_right).trans hY⟩
  rw [← inter_union_distrib_left,inter_eq_left.mpr hs]

theorem admissible_valid {n X : ℕ} {D d : ℝ} {i : Bool} {A : Finset ℕ}
    (hp : A ⊆ Nat.primesLE X) (ha : admissible i n X A)
    (hx : log n/3+D-100 ≤ log (X+1:ℝ))
    (hd : d = if i then log n/3-1.25*D else log n/3-D) :
    Valid (log n) D d (if i then 2*(log n-(log n/3+D)+100) else log n) A := by
  cases i
  · exact Or.inl ⟨rfl,hd,product_log hp ha⟩
  · simp only [admissible,ite_true] at ha hd ⊢
    obtain ⟨B,C,rfl,hB,hC⟩ := ha
    refine Or.inr ⟨Or.inr ⟨rfl,hd⟩,B,C,rfl,?_,?_⟩
    · linarith only [terminal_log (subset_union_left.trans hp) hB hx]
    · linarith only [terminal_log (subset_union_right.trans hp) hC hx]

theorem paired_valid {L D d : ℝ} {i : Bool} {A : Finset ℕ}
    (hd : d = if i then L/3-1.25*D else L/3-D)
    (ha : ∃ B C : Finset ℕ, A = B ∪ C ∧
      (∑ p ∈ B, log p) ≤ (if i then L-(L/3+D)+100 else L-(L/3+0.8*D)) ∧
      (∑ p ∈ C, log p) ≤ (if i then L-(L/3+D)+100 else L-(L/3+0.8*D))) :
    Valid L D d (if i then 2*(L-(L/3+D)+100) else 2*(L-(L/3+0.8*D))) A := by
  obtain ⟨B,C,h,hB,hC⟩ := ha
  refine Or.inr ⟨?_,B,C,h,?_,?_⟩
  · cases i
    · exact Or.inl ⟨rfl,hd⟩
    · exact Or.inr ⟨rfl,hd⟩
  · cases i <;> simp only [Bool.false_eq_true,ite_true,ite_false] at hB ⊢ <;> linarith only [hB]
  · cases i <;> simp only [Bool.false_eq_true,ite_true,ite_false] at hC ⊢ <;> linarith only [hC]

/-- Split by tail size. Both extractions supply twice the requested excess. -/
theorem thin_valid :
    ∀ᶠ n : ℕ in atTop, ∀ (t X : ℕ) (D d L' : ℝ),
      let L := log n
      let M := reserve d
      10^7 ≤ t → X ≤ n → π X ≤ t/10^12 → D = log t+log L-L/3 →
      10^8 ≤ D → D ≤ 0.18*L → L/3-1.25*D ≤ d → d ≤ L/3-D →
      L/2 ≤ L' → L' ≤ 2*L → 10^10*M ≤ t → log (2+(t:ℝ)/M) ≤ 10*D →
      ∀ {ι : Type} [DecidableEq ι] (E : Finset ι) (P : ι → Finset ℕ),
      t/10^6 ≤ E.card → E.card ≤ t →
      (∀ j ∈ E, P j ⊆ Nat.primesLE X) →
      (∀ j ∈ E, Valid L D d L' (P j)) →
      (∀ j ∈ E, 3 ≤ (tail d P j).card → ∀ p ∈ tail d P j, log p ≤ L/3+0.8*D) →
      ∃ T ⊆ E, (T.biUnion P).card+2*M ≤ T.card ∧ (T.card:ℝ) ≤ 10^8*M*D := by
  filter_upwards [small,large] with n hs hl t X D d L' L M ht hx hπ heq hD hd hd₁ hd₂
    h₁ h₂ hM hlog ι _ E P he he' hp hv hb
  have ht' : 0 < (t:ℝ) := Nat.cast_pos.mpr (by omega)
  have heq' : exp (L/3+D-log L) = (t:ℝ) := by
    rw [show L/3+D-log L = log t by linarith only [heq],exp_log ht']
  have hb₁ : L/10 ≤ d := by linarith only [hd₁,hd,hD]
  have hb₂ : d ≤ L/3 := by linarith only [hd₂,hD]
  have hc {F : Finset ι} (h : E.card ≤ 2*F.card) :
      (t:ℝ)/10^7 ≤ F.card := by
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast (show t ≤ F.card*10^7 by omega)
  let A := E.filter fun j => (tail d P j).card ≤ 2
  let B := E.filter fun j => ¬(tail d P j).card ≤ 2
  have ha : A ⊆ E := filter_subset _ _
  have hb' : B ⊆ E := filter_subset _ _
  rcases le_or_gt E.card (2*A.card) with h | h
  · obtain ⟨T,hT,h'⟩ := hs A P X t d D hb₁ hb₂ hM hπ (hc h) ((card_le_card ha).trans he')
      hlog (fun j hj => hp j (ha hj)) (fun _ hj => (mem_filter.mp hj).2)
    exact ⟨T,hT.trans ha,h'⟩
  have hh : A.card+B.card = E.card :=
    card_filter_add_card_filter_not (s := E) (fun j => (tail d P j).card ≤ 2)
  have hcard : exp (L/3+D-log L)/10^7 ≤ B.card := by
    rw [heq']
    exact hc (by omega)
  have hlog' : log (2+(B.card:ℝ)/M) ≤ 10*D :=
    (log_le_log (by positivity) (add_le_add_right
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr ((card_le_card hb').trans he')) (by positivity)) _)).trans hlog
  have hlarge (j) (hj : j ∈ B) :
      3 ≤ (tail d P j).card ∧ (∀ p ∈ tail d P j, log p ≤ L/3+0.8*D) ∧
      Valid L D d L' (tail d P j) := by
    have hc' : 3 ≤ (tail d P j).card := lt_of_not_ge (mem_filter.mp hj).2
    exact ⟨hc',hb j (hb' hj) hc',(hv j (hb' hj)).mono (tail_sub _ _ _)⟩
  obtain ⟨T,hT,h'⟩ := hl B P D d L' hD hd hd₁ hd₂ h₁ h₂ hcard hlog'
    (fun j hj => (hp j (hb' hj)).trans (Nat.primesLE_mono hx)) hlarge
  exact ⟨T,hT.trans hb',h'⟩

end KiwiLean.P16a.Cross
