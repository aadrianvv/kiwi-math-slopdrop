import KiwiLean.P5e.ParentTest
import Mathlib.Data.Finset.Max

/-! A parent with many occupied children has a concentrated sibling
side. Excess square occupancy forces horizontal separation on that side. -/
namespace KiwiLean.P5e.Visits
open Finset

theorem many_side (s : Finset ℕ) (pivot k : ℕ) (h : 2*k+1 < s.card) :
    k < (s.filter (· < pivot)).card ∨ k < (s.filter (pivot < ·)).card := by
  by_contra hn
  push Not at hn
  let L := s.filter (· < pivot)
  let U := s.filter (pivot < ·)
  have he : s ⊆ (L ∪ U) ∪ {pivot} := by
    intro i hi
    rcases lt_trichotomy i pivot with h' | rfl | h'
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hi,h'⟩))
    · exact mem_union_right _ (mem_singleton_self _)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hi,h'⟩))
  have hb := (card_le_card he).trans (card_union_le _ _)
  have h' := card_union_le L U
  rw [card_singleton] at hb
  change L.card ≤ k ∧ U.card ≤ k at hn
  omega

theorem pair_square {s : Finset ℕ} (hs : s.Nonempty) {x : ℕ → Plane}
    {R : ℕ} (hR : 0 < R)
    (h : ∀ i ∈ s, ∀ j ∈ s, |(x i).2-(x j).2| ≤ |(x i).1-(x j).1|)
    (hx : ∀ i ∈ s, ∀ j ∈ s, |(x i).1-(x j).1| ≤ 1/(R:ℝ)) :
    ∃ p : Plane, ∀ i ∈ s, InSquare R p (x i) := by
  classical
  let s₁ := s.image (fun i => (x i).1)
  let s₂ := s.image (fun i => (x i).2)
  have h₁ : s₁.Nonempty := hs.image _
  have h₂ : s₂.Nonempty := hs.image _
  let a := s₁.min' h₁
  let b := s₂.min' h₂
  obtain ⟨j,hj,hj'⟩ := mem_image.mp (show a ∈ s₁ from min'_mem s₁ h₁)
  obtain ⟨l,hl,hl'⟩ := mem_image.mp (show b ∈ s₂ from min'_mem s₂ h₂)
  refine ⟨(a+1/(2*(R:ℝ)),b+1/(2*(R:ℝ))),fun i hi => ?_⟩
  have ha : a ≤ (x i).1 := min'_le _ _ (mem_image_of_mem _ hi)
  have hb : b ≤ (x i).2 := min'_le _ _ (mem_image_of_mem _ hi)
  have hau := (abs_le.mp (hx i hi j hj)).2
  have hbu := (abs_le.mp ((h i hi l hl).trans (hx i hi l hl))).2
  have hhalf : 1/(R:ℝ) = 2*(1/(2*(R:ℝ))) := by
    rw [mul_comm (2:ℝ), div_mul_eq_mul_div]
    simp
    field_simp
  rw [hj',hhalf] at hau
  rw [hl',hhalf] at hbu
  exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem separated_side {s : Finset ℕ} {R k : ℕ} (hR : 0 < R) {Y : ℝ → Plane}
    (hc : ∀ p : Plane, (occupied R p Y).card ≤ k)
    (hcard : k < s.card) (t : ℕ → ℝ)
    (hi : ∀ i ∈ s, i < R^2 ∧ i/((R^2:ℕ):ℝ) ≤ t i ∧
      t i ≤ ((i:ℝ)+1)/((R^2:ℕ):ℝ))
    (h : ∀ i ∈ s, ∀ j ∈ s, |(Y (t i)).2-(Y (t j)).2| ≤ |(Y (t i)).1-(Y (t j)).1|) :
    ∃ i ∈ s, ∃ j ∈ s, 1/(R:ℝ) < |(Y (t i)).1-(Y (t j)).1| := by
  classical
  by_contra hn
  push Not at hn
  have hs : s.Nonempty := card_pos.mp (Nat.zero_lt_of_lt hcard)
  obtain ⟨p,hp⟩ := pair_square hs hR h hn
  have hb : s ⊆ occupied R p Y := by
    intro i him
    obtain ⟨h₁,h₂,h₃⟩ := hi i him
    exact mem_filter.mpr ⟨mem_range.mpr h₁,t i,h₂,h₃,hp i him⟩
  exact (not_lt_of_ge ((card_le_card hb).trans (hc p))) hcard

theorem separated_of_passing {s : Finset ℕ} {R : ℕ} (hR : 0 < R)
    {Y : ℝ → Plane} {ε : ℝ} (hc : ¬badParent R ε Y)
    (hcard : Real.sqrt (R:ℝ)/10 < (s.card:ℝ)) (t : ℕ → ℝ)
    (hi : ∀ i ∈ s, i < R^2 ∧ i/((R^2:ℕ):ℝ) ≤ t i ∧
      t i ≤ ((i:ℝ)+1)/((R^2:ℕ):ℝ))
    (h : ∀ i ∈ s, ∀ j ∈ s, |(Y (t i)).2-(Y (t j)).2| ≤ |(Y (t i)).1-(Y (t j)).1|) :
    ∃ i ∈ s, ∃ j ∈ s, 1/(R:ℝ) < |(Y (t i)).1-(Y (t j)).1| := by
  classical
  let k := ⌊Real.sqrt (R:ℝ)/10⌋₊
  apply separated_side (k := k) hR _ _ t hi h
  · intro p
    have H : ((occupied R p Y).card:ℝ) ≤ Real.sqrt (R:ℝ)/10 :=
      le_of_not_gt (fun hp => hc (Or.inl ⟨p,hp⟩))
    exact Nat.le_floor H
  · exact lt_of_not_ge (fun hh => (not_le_of_gt hcard)
      ((show (s.card:ℝ) ≤ k by exact_mod_cast hh).trans (Nat.floor_le (by positivity))))

noncomputable def siblings (s : Finset ℕ) (pivot : ℕ) (b : Bool) : Finset ℕ := by
  classical
  exact s.filter (if b then (pivot < ·) else (· < pivot))

/-- If the occupied parent is large and both sibling-piece tests pass,
one piece contains an ordered pair separated by more than a cell width
horizontally. The witnesses use the same time grid on their own piece. -/
theorem sibling_endpoints {R pivot : ℕ} (hR : 0 < R) (hlarge : 4 ≤ (R:ℝ))
    {s : Finset ℕ} (hs : Real.sqrt (R:ℝ) ≤ s.card) (ε : ℝ)
    (Y : Bool → ℝ → Plane) (t : ℕ → ℝ)
    (hc : ∀ b, ¬badParent R ε (Y b))
    (hi : ∀ i ∈ s, i < R^2 ∧ i/((R^2:ℕ):ℝ) ≤ t i ∧
      t i ≤ ((i:ℝ)+1)/((R^2:ℕ):ℝ))
    (h : ∀ b i, i ∈ siblings s pivot b → ∀ j ∈ siblings s pivot b,
      |(Y b (t i)).2-(Y b (t j)).2| ≤ |(Y b (t i)).1-(Y b (t j)).1|) :
    ∃ b i, i ∈ siblings s pivot b ∧ ∃ j ∈ siblings s pivot b,
      1/(R:ℝ) < |(Y b (t i)).1-(Y b (t j)).1| := by
  classical
  let k := ⌊Real.sqrt (R:ℝ)/10⌋₊
  have hk : (k:ℝ) ≤ Real.sqrt (R:ℝ)/10 := Nat.floor_le (by positivity)
  have ho : (2:ℝ) ≤ Real.sqrt (R:ℝ) := by
    calc
      (2:ℝ) = Real.sqrt 4 := by rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]
      _ ≤ Real.sqrt (R:ℝ) := Real.sqrt_le_sqrt hlarge
  have he : (2*(k:ℝ)+1) < s.card := by linarith
  have hm := many_side s pivot k (by exact_mod_cast he)
  have hb : ∃ b, k < (siblings s pivot b).card := by
    rcases hm with hm|hm
    · exact ⟨false,by simpa [siblings] using hm⟩
    · exact ⟨true,by simpa [siblings] using hm⟩
  obtain ⟨b,hb⟩ := hb
  have hu : Real.sqrt (R:ℝ)/10 < ((siblings s pivot b).card:ℝ) := by
    exact lt_of_not_ge (fun hn => (not_le_of_gt hb) (Nat.le_floor hn))
  have hi' : ∀ i ∈ siblings s pivot b, i < R^2 ∧ i/((R^2:ℕ):ℝ) ≤ t i ∧
      t i ≤ ((i:ℝ)+1)/((R^2:ℕ):ℝ) :=
    fun i hi' => hi i (by unfold siblings at hi'; exact filter_subset _ _ hi')
  obtain ⟨i,hi,j,hj,hij⟩ := separated_of_passing hR (hc b) hu t hi' (h b)
  exact ⟨b,i,hi,j,hj,hij⟩

#print axioms many_side
#print axioms sibling_endpoints
#print axioms separated_of_passing
#print axioms separated_side
end KiwiLean.P5e.Visits
