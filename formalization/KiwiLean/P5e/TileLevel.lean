import KiwiLean.P5e.TileSide
import KiwiLean.P5e.TilePair

/-! A single large regular level forces a spatial defect at the
chosen scale. Only the valid surrogate is tested. -/
namespace KiwiLean.P5e.Spatial
open Finset Visits
noncomputable section

def Rule (δ ε L : ℝ) (R : ℕ) :=
  ∀ {I : Tile} {S : Set ℝ} {f : ℝ → ℝ} {X : ℝ → Plane} {z : Plane} {a b ρ : ℝ},
    Short f → I.lo ≤ a → b ≤ I.hi → 1/(R:ℝ) ≤ ρ*(b-a) →
    0 < ρ → ρ*I.len = L → Realized X S f a b ρ ρ z → ¬ badParent R ε X → I.Bad S f δ

theorem rule_exists {R : ℕ} (hR : 0 < R) {L ε : ℝ} (hε : 0 < ε) (hL : 0 < L) :
    ∃ δ > 0, δ ≤ 1 ∧ Rule δ ε L R := by
  obtain ⟨δ,hd,hu,h⟩ := Tile.forcing
    (by positivity : 0 < 1/(2*(R:ℝ))) hε hL zero_lt_one
  refine ⟨δ,hd,hu,?_⟩
  intro I S f X z a b ρ hf hl hu' hs hp he hr hx
  exact h hf hl hu' (le_trans (le_of_eq (by ring)) hs) hp hp
    (by rw [one_mul]) he.le hr (fun hb ↦ hx (.inr hb))

variable {T : Type*} [LinearOrder T] {E : Set T}
  {Y τ : T → ℝ} {f : ℝ → ℝ} {X : ℝ → Plane} {z : Plane}
  {ρ δ ε L x : ℝ} {R pivot : ℕ} {b : Bool}

omit [LinearOrder T] in
theorem agrees.short (h : agrees E Y τ f X R pivot b z ρ)
    (hf : Short f) {l r : T} (hl : l ∈ E) (hr : r ∈ E)
    (ha : Side R pivot b (τ l)) (hb : Side R pivot b (τ r)) :
    |(X (τ l)).2-(X (τ r)).2| ≤ |(X (τ l)).1-(X (τ r)).1| := by
  obtain ⟨h₁,h₂⟩ := h l hl ha
  obtain ⟨h₃,h₄⟩ := h r hr hb
  rw [h₁,h₂,h₃,h₄,add_sub_add_left_eq_sub,add_sub_add_left_eq_sub,← mul_sub,← mul_sub,
    abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (hf _ _) (abs_nonneg _)

theorem Rule.bad_level (rule : Rule δ ε L R)
    (hR : 0 < R) (hlarge : 4 ≤ (R:ℝ)) (hy : MonotoneOn Y E) (ht : StrictMono τ)
    (hf : Short f) (hp : 0 < ρ)
    {s : Finset ℕ} (hs : Real.sqrt (R:ℝ) ≤ s.card) (q : ℕ → T)
    (hsamp : ∀ i ∈ s, q i ∈ E ∧ Sample R i (τ (q i)) ∧ 6*ρ*|x-Y (q i)| ≤ L)
    (hc : ¬ badParent R ε X)
    (hz : ∀ b : Bool, ∃ z, agrees E Y τ f X R pivot b z ρ)
    (I : Tile) (hm : I.margin x) (hL : ρ*I.len = L) :
    I.Bad (Y '' E) f δ := by
  classical
  choose z hz using hz
  have hw (b : Bool) (i : ℕ) (hi : i ∈ siblings s pivot b) :
      q i ∈ E ∧ Side R pivot b (τ (q i)) ∧ 6*ρ*|x-Y (q i)| ≤ L := by
    obtain ⟨he,hc',hu⟩ := hsamp i (filter_subset _ _ hi)
    exact ⟨he,hc'.side hR hi,hu⟩
  obtain ⟨b,i,hi,j,hj,hij⟩ := sibling_endpoints (pivot := pivot) hR hlarge hs ε
    (fun _ ↦ X) (fun i ↦ τ (q i)) (fun _ ↦ hc) (fun i hi ↦ (hsamp i hi).2.1)
    (fun b i hi j hj ↦ (hz b).short hf (hw b i hi).1 (hw b j hj).1
      (hw b i hi).2.1 (hw b j hj).2.1)
  have he (l r : ℕ) (hl : l ∈ siblings s pivot b) (hr : r ∈ siblings s pivot b)
      (hd : 1/(R:ℝ) < (X (τ (q r))).1-(X (τ (q l))).1) :
      I.Bad (Y '' E) f δ := by
    obtain ⟨hl',ha,ha'⟩ := hw b l hl
    obtain ⟨hr',hb,hb'⟩ := hw b r hr
    rw [(hz b _ hr' hb).1,(hz b _ hl' ha).1,add_sub_add_left_eq_sub,← mul_sub] at hd
    have hu := hm.interior (a := Y (q l)) (b := Y (q r)) hp
      ((mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)).trans (ha'.trans_eq hL.symm))
      ((mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)).trans
        (by rw [abs_sub_comm]; exact hb'.trans_eq hL.symm))
    exact rule hf hu.1 hu.2 hd.le hp hL ((hz b).realized hy ht hp hl' hr' ha hb) hc
  rcases lt_abs.mp hij with h | h
  · exact he j i hj hi h
  · exact he i j hi hj (by linarith only [h])

#print axioms Rule.bad_level
end
end KiwiLean.P5e.Spatial