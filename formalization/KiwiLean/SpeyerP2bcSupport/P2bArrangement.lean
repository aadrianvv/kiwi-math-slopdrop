module

public import KiwiLean.SpeyerP2bcSupport.P2bChamberAffine

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Set
open scoped Topology BigOperators Classical
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

instance : Fintype CutSign :=
  ⟨{CutSign.neg,CutSign.zero,CutSign.pos},fun x=>by cases x <;> simp⟩

abbrev HyperCut (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  (V→L[ℝ]ℝ) × ℝ

def Pattern : ℕ→Type
  | 0 => Unit
  | n+1 => CutSign × Pattern n

instance patternFintype (n : ℕ) : Fintype (Pattern n) := by
  induction n with
  | zero => exact (inferInstance : Fintype Unit)
  | succ n ih => exact (inferInstance : Fintype (CutSign × Pattern n))

def patternRegion : (L : List (HyperCut V)) → Pattern L.length → Set V
  | [],_ => univ
  | h::t,s => s.1.strict h.1 h.2 ∩ patternRegion t s.2

noncomputable def polyDim (S : Set V) : ℕ := Module.finrank ℝ (affineSpan ℝ S).direction

noncomputable def signedOpenClosure (U : Set V) (x : V) : ℚ :=
  (-1:ℚ)^(polyDim (closure U)) * indicator (closure U) x

noncomputable def signedClosed (S : Set V) (x : V) : ℚ :=
  (-1:ℚ)^(polyDim S) * indicator S x

theorem signed_one_cut (S : Set V) (hs : Convex ℝ S) (hc : IsClosed S)
    (L : V→L[ℝ]ℝ) (c : ℝ) (x : V) :
    signedClosed S x =
      ∑ s : CutSign, signedOpenClosure (intrinsicInterior ℝ S ∩ s.strict L c) x := by
  classical
  by_cases hne : S.Nonempty
  · let Q (s : CutSign) := intrinsicInterior ℝ S ∩ s.strict L c
    rcases one_cut_closed_indicator S hs hc hne L c Q (fun _=>rfl) with ⟨s,no,eq⟩|⟨all,he⟩
    · rw [Finset.sum_eq_single s]
      · change signedClosed S x = signedOpenClosure (Q s) x
        rw [signedClosed,signedOpenClosure,eq]
      · intro t _ ht
        change signedOpenClosure (Q t) x=0
        simp [signedOpenClosure,no _ ht,indicator]
      · simp
    · have hL : polyDim (closure (Q .neg))=polyDim S := by
        unfold polyDim Q
        rw [affineSpan_closure_side S L c .neg (by decide) (all _)]
      have hR : polyDim (closure (Q .pos))=polyDim S := by
        unfold polyDim Q
        rw [affineSpan_closure_side S L c .pos (by decide) (all _)]
      obtain ⟨z,hz,hz0⟩ := all .zero
      obtain ⟨a,ha,ha0⟩ := all .neg
      have hzD : polyDim (closure (Q .zero))+1=polyDim S :=
        affineDim_closure_center S L c hz hz0 ha ((show L a<c from ha0).ne)
      have hZ : (-1:ℚ)^(polyDim (closure (Q .zero))) = -(-1:ℚ)^(polyDim S) := by
        rw [←hzD,pow_succ]; ring
      have univE : (Finset.univ : Finset CutSign)={.neg,.zero,.pos} := rfl
      rw [univE,Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
      change signedClosed S x = signedOpenClosure (Q .neg) x +
        (signedOpenClosure (Q .zero) x+signedOpenClosure (Q .pos) x)
      rw [signedClosed,signedOpenClosure,signedOpenClosure,signedOpenClosure,hL,hR,hZ,he]
      ring
  · have H : S=∅ := Set.not_nonempty_iff_eq_empty.mp hne
    simp [signedClosed,signedOpenClosure,H,indicator]

set_option maxHeartbeats 600000 in
theorem signed_arrangement (L : List (HyperCut V)) (S : Set V)
    (hs : Convex ℝ S) (hc : IsClosed S) (x : V) :
    signedClosed S x =
      ∑ s : Pattern L.length, signedOpenClosure (intrinsicInterior ℝ S ∩ patternRegion L s) x := by
  classical
  induction L generalizing S with
  | nil =>
    change signedClosed S x = ∑ _s : Unit, signedOpenClosure (intrinsicInterior ℝ S ∩ univ) x
    by_cases hne : S.Nonempty
    · simp [signedClosed,signedOpenClosure,closure_intrinsic_eq_of_closed S hs hc hne]
    · have H : S=∅ := Set.not_nonempty_iff_eq_empty.mp hne
      simp [signedClosed,signedOpenClosure,H,indicator]
  | cons h t ih =>
    let Q (s : CutSign) := intrinsicInterior ℝ S ∩ s.strict h.1 h.2
    have eq (s : CutSign) : intrinsicInterior ℝ (closure (Q s))=Q s := by
      by_cases hne : (Q s).Nonempty
      · exact intrinsicInterior_closure_chamber S hs h.1 h.2 s hne
      · have E := Set.not_nonempty_iff_eq_empty.mp hne
        rw [E,closure_empty]
        exact Set.eq_empty_of_subset_empty intrinsicInterior_subset
    have cQ (s : CutSign) : Convex ℝ (closure (Q s)) :=
      ((intrinsicInterior_convex S hs).inter (s.strict_convex h.1 h.2)).closure
    change signedClosed S x = ∑ s : CutSign × Pattern t.length,
      signedOpenClosure (intrinsicInterior ℝ S ∩ (s.1.strict h.1 h.2 ∩ patternRegion t s.2)) x
    rw [Fintype.sum_prod_type]
    rw [signed_one_cut S hs hc h.1 h.2 x]
    apply Finset.sum_congr rfl
    intro s _
    have H := ih (closure (Q s)) (cQ s) isClosed_closure
    simpa only [eq,Q,inter_assoc,signedClosed,signedOpenClosure] using H

omit [FiniteDimensional ℝ V] in
theorem pattern_same_comparison (L : List (HyperCut V)) (s : Pattern L.length)
    {x y : V} (hx : x∈patternRegion L s) (hy : y∈patternRegion L s)
    (h : HyperCut V) (hh : h∈L) :
    (h.1 x ≤ h.2 ↔ h.1 y ≤ h.2) ∧ (h.1 x = h.2 ↔ h.1 y = h.2) := by
  induction L with
  | nil => simp at hh
  | cons k t ih =>
    change x∈s.1.strict k.1 k.2 ∩ patternRegion t s.2 at hx
    change y∈s.1.strict k.1 k.2 ∩ patternRegion t s.2 at hy
    rcases List.mem_cons.mp hh with rfl|ht
    · obtain ⟨rx,_⟩ := hx
      obtain ⟨ry,_⟩ := hy
      cases j : s.1
      · rw [j] at rx ry
        change h.1 x<h.2 at rx
        change h.1 y<h.2 at ry
        simp [rx.le,ry.le,rx.ne,ry.ne]
      · rw [j] at rx ry
        change h.1 x=h.2 at rx
        change h.1 y=h.2 at ry
        simp [rx,ry]
      · rw [j] at rx ry
        change h.2<h.1 x at rx
        change h.2<h.1 y at ry
        simp [rx.not_ge,ry.not_ge,rx.ne.symm,ry.ne.symm]
    · exact ih s.2 hx.2 hy.2 ht

#print axioms pattern_same_comparison
#print axioms signed_arrangement
end KiwiLean.Speyer.Structure.Penultimate
