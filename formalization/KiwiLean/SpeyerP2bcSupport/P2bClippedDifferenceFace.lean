module

public import Mathlib.Tactic

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open scoped Classical BigOperators
open Set

variable {E A : Type*}

def clippedDifferenceFace (head tail : A → E) (b : A → ℝ)
    (bounds : Set A) (active : Set A) (l u : E → ℝ) : Set (E → ℝ) :=
  {p | (∀ e, p e ∈ Icc (l e) (u e)) ∧
        (∀ i ∈ bounds, p (head i) - p (tail i) ≤ b i) ∧
        (∀ i ∈ active, p (head i) - p (tail i) = b i)}

theorem clippedDifferenceFace_compact (head tail : A → E) (b : A → ℝ)
    (bounds active : Set A) (l u : E → ℝ) :
    IsCompact (clippedDifferenceFace head tail b bounds active l u) := by
  let box : Set (E → ℝ) := Set.pi Set.univ (fun e => Icc (l e) (u e))
  let C : Set (E → ℝ) :=
    (⋂ i ∈ bounds, {p : E → ℝ | p (head i) - p (tail i) ≤ b i}) ∩
    (⋂ i ∈ active, {p : E → ℝ | p (head i) - p (tail i) = b i})
  have H : clippedDifferenceFace head tail b bounds active l u = box ∩ C := by
    ext p
    simp only [box,C,clippedDifferenceFace,mem_ofPred_eq,mem_inter_iff,mem_univ_pi,mem_iInter]
  rw [H]
  apply (isCompact_univ_pi (fun i => isCompact_Icc)).inter_right
  apply IsClosed.inter
  · apply isClosed_iInter; intro i
    apply isClosed_iInter; intro hi
    exact isClosed_le ((continuous_apply (head i)).sub (continuous_apply (tail i))) continuous_const
  · apply isClosed_iInter; intro i
    apply isClosed_iInter; intro hi
    exact isClosed_eq ((continuous_apply (head i)).sub (continuous_apply (tail i))) continuous_const

theorem min_shift_preserves_difference_upper (r s t u c d b : ℝ)
    (hr : r-s ≤ b) (ht : t-u ≤ b) :
    min (r+c) (t+d) - min (s+c) (u+d) ≤ b := by
  rcases le_total (s+c) (u+d) with h|h
  · rw [min_eq_left h]
    linarith [min_le_left (r+c) (t+d)]
  · rw [min_eq_right h]
    linarith [min_le_right (r+c) (t+d)]

theorem clippedDifferenceFace_min_closed (head tail : A → E) (b : A → ℝ)
    (bounds active : Set A) (l u : E → ℝ) (p q : E → ℝ) (s t : ℝ)
    (hp : p ∈ clippedDifferenceFace head tail b bounds active l u)
    (hq : q ∈ clippedDifferenceFace head tail b bounds active l u) (hs : min s t = 0) :
    (fun e => min (p e+s) (q e+t)) ∈
      clippedDifferenceFace head tail b bounds active l u := by
  have ps : 0 ≤ s := hs ▸ min_le_left s t
  have pt : 0 ≤ t := hs ▸ min_le_right s t
  refine ⟨?_,?_,?_⟩
  · intro e
    refine ⟨le_min (by linarith [(hp.1 e).1]) (by linarith [(hq.1 e).1]),?_⟩
    rcases le_total s t with h|h
    · have h0 := hs
      rw [min_eq_left h] at h0
      linarith [(hp.1 e).2,min_le_left (p e+s) (q e+t)]
    · have h0 := hs
      rw [min_eq_right h] at h0
      linarith [(hq.1 e).2,min_le_right (p e+s) (q e+t)]
  · intro i hi
    exact min_shift_preserves_difference_upper _ _ _ _ _ _ _ (hp.2.1 i hi) (hq.2.1 i hi)
  · intro i hi
    have H₁ := min_shift_preserves_difference_upper _ _ _ _ s t _
      (hp.2.2 i hi).le (hq.2.2 i hi).le
    have H₂ := min_shift_preserves_difference_upper (p (tail i)) (p (head i))
      (q (tail i)) (q (head i)) s t (-b i) (by linarith [hp.2.2 i hi]) (by linarith [hq.2.2 i hi])
    exact le_antisymm H₁ (by linarith)

theorem one_box_captures_finite_regions [Fintype E] {I : Type*} [Fintype I]
    (S : I → Set (E → ℝ)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ i, (S i).Nonempty →
      (S i ∩ Set.pi Set.univ (fun _ => Icc (-R) R)).Nonempty := by
  classical
  have choosePoint (i : I) : ∃ p : E → ℝ, (S i).Nonempty → p ∈ S i := by
    by_cases h : (S i).Nonempty
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    · exact ⟨0,fun h' => (h h').elim⟩
  choose p hp using choosePoint
  let R : ℝ := ∑ x : I × E, |p x.1 x.2|
  refine ⟨R,Finset.sum_nonneg (fun _ _=>abs_nonneg _),?_⟩
  intro i hi
  refine ⟨p i,hp i hi,?_⟩
  intro e _
  have K : |p i e| ≤ R := Finset.single_le_sum (f:=fun x : I × E => |p x.1 x.2|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ (i,e))
  exact abs_le.mp K

#print axioms clippedDifferenceFace_compact
#print axioms clippedDifferenceFace_min_closed
#print axioms one_box_captures_finite_regions
end KiwiLean.Speyer.Structure.Cells
