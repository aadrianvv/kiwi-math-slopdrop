module

public import KiwiLean.Wave14_4PaddingBase

/-! Simultaneous sphere and ball induction for padding on the low labels. -/
public section
namespace KiwiLean.Wave14_4

open Finset

private theorem ball_negative_empty (d n : ℕ) {i : ℤ} (hi : i < 0) :
    ballFacets d n i = ∅ := by
  rw [ballFacets_eq,ite_eq_left hi]

private theorem ball_zero_missing {d n : ℕ} (hd : 1 ≤ d) (hn : d+1 ≤ n)
    {f : Facet} (hf : f ∈ ballFacets d n 0) : (1:ℤ) ∉ f ∧ (-2:ℤ) ∉ f := by
  induction d using Nat.strong_induction_on generalizing n f with
  | h d ih =>
    rw [ballFacets_eq,ite_eq_right (by decide : ¬(0:ℤ)<0),
      ite_eq_right (show ¬(d%2=1 ∧ (0:ℤ)=((d+1)/2 : ℕ)) by omega)] at hf
    by_cases h₁ : d=1
    · rw [ite_eq_left h₁] at hf
      obtain rfl := mem_singleton.mp hf
      simp only [mem_insert,mem_singleton,not_or]
      omega
    · rw [ite_eq_right h₁,ite_eq_right (show ¬(d=0 ∨ n=0) by omega),
        show (0:ℤ)-1=-1 by decide,ball_negative_empty _ _ (by decide : (-1:ℤ)<0)] at hf
      have hf' : f ∈ coneFacets (ballFacets (d-1) (n-1) 0) n := by
        simpa [negateFacets,coneFacets] using hf
      obtain ⟨g,hg,rfl⟩ := mem_image.mp hf'
      obtain ⟨hpos,hneg⟩ := ih (d-1) (by omega) (by omega) (by omega) hg
      simp only [mem_insert,not_or]
      exact ⟨⟨by omega,hpos⟩,⟨by omega,hneg⟩⟩

private theorem pad_ball_negative_one {d n : ℕ} (hd : 1 ≤ d) (hn : d+1 ≤ n) :
    PadRel (ballFacets (d+2) (n+2) 0) (ballFacets d n (-1)) := by
  rw [ball_negative_empty _ _ (by decide : (-1:ℤ)<0)]
  intro s
  have noFace : ∀ f ∈ ballFacets (d+2) (n+2) 0, ¬ paddingFace true s ⊆ f := by
    intro f hf hs
    obtain ⟨hpos,hneg⟩ := ball_zero_missing (by omega) (by omega) hf
    cases s
    · exact hneg (hs (by decide : (-2:ℤ) ∈ paddingFace true false))
    · exact hpos (hs (by decide : (1:ℤ) ∈ paddingFace true true))
  have empty : facetLink (paddingFace true s) (ballFacets (d+2) (n+2) 0) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro f hf
    obtain ⟨g,hg,hs,_⟩ := mem_facetLink.mp hf
    exact noFace g hg hs
  rw [empty]
  simp [facetLink,shiftFamily,mapFamily]

private theorem pad_ball_ordinary {d n : ℕ} {i : ℤ}
    (hd : 2 ≤ d) (hn : d+1 ≤ n) (hi : 0 ≤ i) (hi' : i ≤ (d/2 : ℕ))
    (h₀ : PadRel (ballFacets ((d-1)+2) ((n-1)+2) (i+1)) (ballFacets (d-1) (n-1) i))
    (h₁ : PadRel (ballFacets ((d-1)+2) ((n-1)+2) ((i-1)+1)) (ballFacets (d-1) (n-1) (i-1))) :
    PadRel (ballFacets (d+2) (n+2) (i+1)) (ballFacets d n i) := by
  rw [ballFacets_eq (d+2) (n+2) (i+1),ballFacets_eq d n i]
  rw [ite_eq_right (show ¬i+1<0 by omega),ite_eq_right (show ¬i<0 by omega),
    ite_eq_right (show ¬((d+2)%2=1 ∧ i+1=((d+2+1)/2 : ℕ)) by omega),
    ite_eq_right (show ¬(d%2=1 ∧ i=((d+1)/2 : ℕ)) by omega),
    ite_eq_right (show d+2≠1 by omega),ite_eq_right (show d≠1 by omega),
    ite_eq_right (show ¬(d+2=0 ∨ n+2=0) by omega),
    ite_eq_right (show ¬(d=0 ∨ n=0) by omega)]
  have hpos := pad_cone (v := (n:ℤ)) h₀ (by rw [Int.natAbs_natCast]; omega)
  have hneg := pad_cone (v := -(n:ℤ)) (pad_negate h₁)
    (by rw [Int.natAbs_neg,Int.natAbs_natCast]; omega)
  rw [padShift_nat (by omega : 0 < n)] at hpos
  rw [padShift_neg,padShift_nat (by omega : 0 < n)] at hneg
  have hh := pad_union hpos hneg
  rw [show (d-1)+2=d+2-1 by omega,show (n-1)+2=n+2-1 by omega,
    show i-1+1=i+1-1 by omega] at hh
  exact hh

private theorem pad_ball_exceptional {d n : ℕ} {i : ℤ}
    (hodd : d%2=1) (hi : i=((d+1)/2 : ℕ))
    (hs : PadRel (deltaFacets (d+2) (n+2)) (deltaFacets d n))
    (h₁ : PadRel (ballFacets (d+2) (n+2) ((i-1)+1)) (ballFacets d n (i-1))) :
    PadRel (ballFacets (d+2) (n+2) (i+1)) (ballFacets d n i) := by
  rw [ballFacets_eq (d+2) (n+2) (i+1),ballFacets_eq d n i]
  rw [ite_eq_right (show ¬i+1<0 by omega),ite_eq_right (show ¬i<0 by omega),
    ite_eq_left (show (d+2)%2=1 ∧ i+1=((d+2+1)/2 : ℕ) by omega),
    ite_eq_left ⟨hodd,hi⟩]
  rw [show (i+1)-1=(i-1)+1 by omega]
  exact pad_sdiff hs h₁

private theorem pad_sphere_growth {d n : ℕ} (hd : 2 ≤ d) (hn : d+1 < n)
    (hs : PadRel (deltaFacets (d+2) ((n-1)+2)) (deltaFacets d (n-1)))
    (hb : PadRel (ballFacets (d+2) ((n-1)+2) ((((d-1)/2 : ℕ):ℤ)+1))
      (ballFacets d (n-1) ((d-1)/2 : ℕ))) :
    PadRel (deltaFacets (d+2) (n+2)) (deltaFacets d n) := by
  have low := delta_growth (D := d) (M := n-1) hd (by omega)
  rw [show n-1+1=n by omega] at low
  rw [low,show n+2=(n+1)+1 by omega,delta_growth (D := d+2) (M := n+1) (by omega) (by omega)]
  have hh := pad_grow hs hb (by omega : 3 ≤ n)
  rw [show (n-1)+2=n+1 by omega,
    show ((((d-1)/2 : ℕ):ℤ)+1) = ((d+2-1)/2 : ℕ) by omega,
    show n+2=(n+1)+1 by omega] at hh
  exact hh

/-- Simultaneous lifting for the sphere and every admissible ball index.
Only the dimension-one and cross-polytope comparisons enter as base premises.
The ordinary and exceptional ball recursions are both checked. -/
theorem pad_family_induction
    (cycleBase : ∀ n, 2 ≤ n → PadRel (deltaFacets 3 (n+2)) (deltaFacets 1 n))
    (ballBase : ∀ n, 2 ≤ n → ∀ i : ℤ, -1 ≤ i → i ≤ 1 →
      PadRel (ballFacets 3 (n+2) (i+1)) (ballFacets 1 n i))
    (crossBase : ∀ d, 1 ≤ d → PadRel (deltaFacets (d+2) (d+3)) (deltaFacets d (d+1)))
    (d n : ℕ) (hd : 1 ≤ d) (hn : d+1 ≤ n) :
    PadRel (deltaFacets (d+2) (n+2)) (deltaFacets d n) ∧
      ∀ i : ℤ, -1 ≤ i → i ≤ ((d+1)/2 : ℕ) →
        PadRel (ballFacets (d+2) (n+2) (i+1)) (ballFacets d n i) := by
  induction n using Nat.strong_induction_on generalizing d with
  | h n ih =>
    by_cases h₁ : d=1
    · subst d
      exact ⟨cycleBase n hn,ballBase n hn⟩
    have h₂ : 2 ≤ d := by omega
    have lower := ih (n-1) (by omega) (d-1) (by omega) (by omega)
    have hs : PadRel (deltaFacets (d+2) (n+2)) (deltaFacets d n) := by
      by_cases hcross : n=d+1
      · subst n
        exact crossBase d hd
      · have prev := ih (n-1) (by omega) d hd (by omega)
        exact pad_sphere_growth h₂ (by omega) prev.1 (prev.2 _ (by omega) (by omega))
    refine ⟨hs,?_⟩
    have ord (i : ℤ) (hi : 0 ≤ i) (hi' : i ≤ (d/2 : ℕ)) :
        PadRel (ballFacets (d+2) (n+2) (i+1)) (ballFacets d n i) :=
      pad_ball_ordinary h₂ hn hi hi' (lower.2 _ (by omega) (by omega))
        (lower.2 _ (by omega) (by omega))
    intro i hi hi'
    by_cases hneg : i<0
    · obtain rfl : i = -1 := by omega
      exact pad_ball_negative_one hd hn
    by_cases hsmall : i ≤ (d/2 : ℕ)
    · exact ord i (by omega) hsmall
    · exact pad_ball_exceptional (by omega) (by omega) hs (ord (i-1) (by omega) (by omega))

/-- The fixed face `{-3,4}` of the larger Lambda sphere has the smaller
Lambda sphere as its link, with both new absolute labels removed. -/
theorem lambda_padded_link_of_rel {d n : ℕ}
    (h : PadRel (deltaFacets (d+4) (n+4)) (deltaFacets (d+2) (n+2))) :
    facetLink {-3,4} (lambdaFacets (d+2) (n+2)) = shiftFamily (lambdaFacets d n) := by
  unfold lambdaFacets
  rw [facetLink_assoc (by decide : Disjoint ({-3,4} : Facet) {1,2})]
  rw [show ({-3,4} : Facet) ∪ {1,2} = paddingFace true true by decide]
  exact h true

/-- The padding identities in all admissible dimensions and indices. -/
theorem padded_family (d n : ℕ) (hd : 1 ≤ d) (hn : d+1 ≤ n) :
    PadRel (deltaFacets (d+2) (n+2)) (deltaFacets d n) ∧
      ∀ i : ℤ, -1 ≤ i → i ≤ ((d+1)/2 : ℕ) →
        PadRel (ballFacets (d+2) (n+2) (i+1)) (ballFacets d n i) := by
  apply pad_family_induction (fun _ hn => pad_cycle_base hn) (fun _ hn _ => pad_ball_one hn)
    ?_ d n hd hn
  intro q hq
  by_cases h : q=1
  · subst q
    exact pad_cycle_base (by decide : 2 ≤ 2)
  rw [deltaFacets_eq (q+2),deltaFacets_eq q]
  rw [ite_eq_right (show q+2≠1 by omega),ite_eq_right h,
    ite_eq_left (show q+3=q+2+1 by omega),ite_eq_left rfl]
  exact pad_cross_base q hq

/-- A fixed low-label face gives dimension descent by two, with the
vertex labels shifted away from the deleted axes. -/
theorem lambda_fixed_link {d n : ℕ} (hd : 1 ≤ d) (hn : d+1 ≤ n) :
    facetLink {-3,4} (lambdaFacets (d+2) (n+2)) = shiftFamily (lambdaFacets d n) :=
  lambda_padded_link_of_rel
    (padded_family (d+2) (n+2) (hd.trans (Nat.le_add_right d 2)) (by omega)).1

private theorem lambda_pad_facet {d n : ℕ} (hd : 1 ≤ d) (hn : d+1 ≤ n) {f : Facet}
    (hf : f ∈ lambdaFacets d n) :
    (f.map padShift) ∪ {-3,4} ∈ lambdaFacets (d+2) (n+2) := by
  have h : f.map padShift ∈ facetLink {-3,4} (lambdaFacets (d+2) (n+2)) := by
    rw [lambda_fixed_link hd hn]
    exact mem_image.mpr ⟨f,hf,rfl⟩
  obtain ⟨g,hg,ha,eq⟩ := mem_facetLink.mp h
  rwa [←eq,sdiff_union_of_subset ha]

/-- Padding a retained facet gives the same lifted facet on both sides of
the next growth step. The padding labels are independent of the index. -/
theorem lambda_retained_padding {d n : ℕ} (hd : 1 ≤ d) (hn : d+1 ≤ n) {f : Facet}
    (hf : f ∈ lambdaFacets d n ∩ lambdaFacets d (n+1)) :
    (f.map padShift) ∪ {-3,4} ∈
      lambdaFacets (d+2) (n+2) ∩ lambdaFacets (d+2) (n+3) := by
  obtain ⟨h₀,h₁⟩ := mem_inter.mp hf
  exact mem_inter.mpr ⟨lambda_pad_facet hd hn h₀,lambda_pad_facet hd (by omega) h₁⟩

#print axioms padded_family
#print axioms lambda_fixed_link
#print axioms lambda_retained_padding

end KiwiLean.Wave14_4
