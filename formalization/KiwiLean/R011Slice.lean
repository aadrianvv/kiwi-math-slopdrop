import KiwiLean.R011BuildCube
import KiwiLean.R011Pivots
import KiwiLean.R011Merge
import KiwiLean.R011CapUnary

namespace KiwiLean.R011
open Finset
variable {α : Type} [DecidableEq α] {s I : Finset α} {A : Finset (Finset α)}
    {w : α → α → ℝ} {b : α → ℝ}

/-- The nonempty exposure blocks can all be merged, since each has size at least two. -/
private theorem trace_factor {F : Finset (Finset α)} {L : List ℕ}
    (tr : ExposureTrace F L) :
    L = [] ∨ (2 ≤ L.sum ∧ (L.map exposureDensity).prod ≤ f L.sum) := by
  induction tr with
  | start => exact Or.inl rfl
  | next F U V blocks _ _ _ hv _ _ _ ih =>
    right
    simp only [List.sum_cons, List.map_cons, List.prod_cons]
    refine ⟨by omega,?_⟩
    rcases ih with rfl | ⟨hb,bound⟩
    · simpa using exposure_le_f V.card
    calc
      _ ≤ exposureDensity V.card * f blocks.sum :=
        mul_le_mul_of_nonneg_left bound (by unfold exposureDensity; positivity)
      _ ≤ f V.card * f blocks.sum := mul_le_mul_of_nonneg_right (exposure_le_f _) (f_nonneg _)
      _ ≤ _ := f_merge hv hb

/-- Additional fixed pivots halve the normalized density at each step. -/
private theorem absorb {z : ℚ} {t r : ℕ} (ht : 2 ≤ t) (le : t ≤ r)
    (h : z / 2^t ≤ f t) : z / 2^r ≤ f r := by
  induction r, le using Nat.le_induction with
  | base => exact h
  | succ r hr ih =>
    rw [pow_succ, ← div_div]
    exact (div_le_div_of_nonneg_right ih (by decide : (0 : ℚ) ≤ 2)).trans (f_half (ht.trans hr))

/-- If the pivots were empty, all coordinates on the ground set would be constant. -/
private theorem pivot_exists (ch : Chart s A I w b) (ha : OnGround s A) (big : 1 < A.card) :
    I.Nonempty := by
  by_contra hn
  have he := not_nonempty_iff_eq_empty.mp hn
  apply big.not_ge
  apply card_le_one.mpr
  intro a aa d da
  ext x
  by_cases xs : x ∈ s
  · have eq : bit a x = bit d x := by rw [ch.repr a aa x xs,ch.repr d da x xs,he]; simp
    by_cases h : x ∈ a <;> simpa [bit,h] using eq
  · simp [show x ∉ a from fun h => xs (ha a aa h),show x ∉ d from fun h => xs (ha d da h)]

/-- Fixing the exposed pattern of a largest fiber produces a cube and a
density bound in terms of the number of pivots outside that cube. -/
theorem slice (ch : Chart s A I w b) (ha : OnGround s A) (ma : Maj s A)
    (mix : ∀ i ∈ I, ∃ j ∈ s, w j i < 0) (big : 1 < A.card) :
    ∃ J D p r, Cube s A J D p ∧ 2 ≤ r ∧ I.card = r + J.card ∧ I.card + J.card ≤ s.card ∧
      (A.card : ℚ) / 2^I.card ≤ f r := by
  let F := A.image (fun a => a ∩ I)
  have fs : ∀ S ∈ F, S ⊆ I := by
    intro S h
    obtain ⟨a,_,rfl⟩ := mem_image.mp h
    exact inter_subset_right
  have tests (j : s) (S : Finset α) (h : S ∈ F) :
      b j + (∑ i ∈ S, w j i) = 0 ∨ b j + (∑ i ∈ S, w j i) = 1 := by
    obtain ⟨a,aa,rfl⟩ := mem_image.mp h
    rw [← ch.repr a aa j j.property]
    by_cases mem : j.val ∈ a <;> simp [bit,mem]
  obtain ⟨T,ts,L,tl,tr,stop⟩ := exists_greedy_trace F I
    (fun j : s => w j.val) (fun j : s => b j.val) fs tests
  have term (j : α) (js : j ∈ s) : (fresh I T (w j)).card ≤ 1 := stop ⟨j,js⟩
  have tn : T.Nonempty := by
    obtain ⟨i,hi⟩ := pivot_exists ch ha big
    by_cases it : i ∈ T
    · exact ⟨i,it⟩
    obtain ⟨j,js,neg⟩ := mix i hi
    obtain ⟨x,xt,_⟩ := (Cap.row ch ma (term j js) ts hi it js neg).2
    exact ⟨x,xt⟩
  have blocks := (trace_factor tr).resolve_left (fun h => by
    have := card_pos.mpr tn
    simp [tl,h] at this)
  have ht : 2 ≤ T.card := tl.symm ▸ blocks.1
  let P := A.image (fun a => a ∩ T)
  have eq : F.image (fun S => S ∩ T) = P := by
    unfold F P
    rw [image_image]
    simp only [Function.comp_def, inter_assoc, inter_eq_right.mpr ts]
  have density : (P.card : ℚ) / 2^T.card ≤ f T.card := by
    rw [← eq,tl]
    exact tr.density_le_product.trans blocks.2
  let G (q : Finset α) := A.filter (fun a => a ∩ T = q)
  have pn : P.Nonempty := (card_pos.mp (show 0 < A.card by omega)).image _
  obtain ⟨q,qp,maxq⟩ := P.exists_max_image (fun z => (G z).card) pn
  have gn : (G q).Nonempty := by
    obtain ⟨a,aa,h⟩ := mem_image.mp qp
    exact ⟨a, mem_filter.mpr ⟨aa,h⟩⟩
  obtain ⟨J,sub,D,p,cube,cnt⟩ := build_cube ch ha ts term (filter_subset _ A) gn
    (fun a h d hd => (mem_filter.mp h).2.trans (mem_filter.mp hd).2.symm)
  have limit : A.card ≤ P.card * 2^J.card := calc
    _ = ∑ z ∈ P, (G z).card := card_eq_sum_card_fiberwise
      (f := fun a => a ∩ T) (fun _ h => mem_image_of_mem _ h)
    _ ≤ ∑ _z ∈ P, 2^J.card := sum_le_sum (fun z hz => (maxq z hz).trans cnt)
    _ = _ := by simp
  have room := (card_le_card sub).trans_eq (card_sdiff_of_subset ts)
  have := card_le_card ts
  let r := I.card - J.card
  have tr' : T.card ≤ r := by unfold r; omega
  have size : I.card = r + J.card := by unfold r; omega
  -- A negative row for each remaining pivot lies outside the pivot set.
  -- Terminality makes these rows distinct.
  have spare : J.card ≤ (s \ I).card := by
    choose g hg hw using fun i : J => mix i.val (mem_sdiff.mp (sub i.property)).1
    have mem (i : J) : g i ∈ s \ I := by
      refine mem_sdiff.mpr ⟨hg i,fun h => ?_⟩
      have neg := hw i
      rw [ch.pivot _ h _ (mem_sdiff.mp (sub i.property)).1] at neg
      split at neg <;> linarith
    have fr (i : J) : i.val ∈ fresh I T (w (g i)) := by
      obtain ⟨hi,it⟩ := mem_sdiff.mp (sub i.property)
      exact mem_fresh.mpr ⟨hi,it,(hw i).ne⟩
    have inj : Function.Injective g := fun i j he => Subtype.ext
      (card_le_one.mp (term _ (hg i)) i.val (fr i) j.val (by rw [he]; exact fr j))
    have cnt := card_le_card (show univ.image g ⊆ s \ I from image_subset_iff.mpr (fun i _ => mem i))
    simpa [card_image_of_injective _ inj] using cnt
  rw [card_sdiff_of_subset ch.sub] at spare
  have := card_le_card ch.sub
  refine ⟨J,D,p,r,cube,ht.trans tr',size,by omega,?_⟩
  calc
    _ ≤ ((P.card : ℚ) * 2^J.card) / 2^I.card :=
      div_le_div_of_nonneg_right (by exact_mod_cast limit) (by positivity)
    _ = (P.card : ℚ) / 2^r := by
      rw [size,pow_add]
      exact mul_div_mul_right _ _ (by positivity)
    _ ≤ _ := absorb ht tr' density

#print axioms slice
end KiwiLean.R011
