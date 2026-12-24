module

public import KiwiLean.SpeyerP2bcSupport.P2bActualBraidPair
public import KiwiLean.SpeyerP2bcSupport.P2bClippedDifferenceFace

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open scoped Classical BigOperators
open Set

variable {n : ℕ}

noncomputable def centerScores (p : Fin (n+1) → ℝ) : RealZeroSum n :=
  ⟨fun i=>p i-(∑ j,p j)/((n+1 : ℕ):ℝ),by
    change (∑ i : Fin (n+1), (p i-(∑ j : Fin (n+1),p j)/((n+1 : ℕ):ℝ))) = 0
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    field_simp
    ring⟩

theorem centerScores_sub (x y : Fin (n+1) → ℝ) :
    centerScores (x-y) = centerScores x-centerScores y := by
  apply Subtype.ext
  funext i
  simp only [centerScores,Submodule.coe_sub,Pi.sub_apply,Finset.sum_sub_distrib,sub_div]
  ring

theorem centerScores_normalized (p : RealZeroSum n) : centerScores p.val = p := by
  apply Subtype.ext
  funext i
  have H : ∑ j,p.val j=0 := p.property
  simp [centerScores,H]

theorem centerScores_diff (p : Fin (n+1) → ℝ) (i j : Fin (n+1)) :
    (centerScores p).val i-(centerScores p).val j = p i-p j := by
  change (p i-_)-(p j-_)=_
  ring

theorem centerScores_second (p w₁ w₂ : Fin (n+1) → ℝ) :
    centerScores (p+w₁) - centerScores (w₁-w₂) = centerScores (p+w₂) := by
  rw [← centerScores_sub]
  congr 1
  abel

theorem exists_refining_order (p : RealZeroSum n) : ∃ s : FinOrder (n+1), refinesPoint s p := by
  let f : Fin (n+1) → ℝᵒᵈ := p.val
  exact ⟨Tuple.sort f,Tuple.monotone_sort f⟩

def PlusShiftedFace (s t : FinOrder (n+1)) (w₁ w₂ : Fin (n+1) → ℝ)
    (J : Finset (Fin n ⊕ Fin n)) : Set (Fin (n+1) → ℝ) :=
  {p | let x := centerScores (p+w₁)
       let d := centerScores (w₁-w₂)
       (refinesPoint s x ∧ refinesPoint t (x-d)) ∧ J ⊆ active (pairRows s t) (pairLevels t d) x}

def pairColor : Fin n ⊕ Fin n → Bool := Sum.elim (fun _=>true) (fun _=>false)

theorem plusShiftedFace_clipped (s t : FinOrder (n+1)) (w₁ w₂ l u : Fin (n+1) → ℝ)
    (J : Finset (Fin n ⊕ Fin n)) :
    (PlusShiftedFace s t w₁ w₂ J ∩ Set.pi Set.univ (fun i=>Icc (l i) (u i))) =
      clippedDifferenceFace (pairEdgeRight s t) (pairEdgeLeft s t)
      (fun a => let w:=if pairColor a then w₁ else w₂
                w (pairEdgeLeft s t a) - w (pairEdgeRight s t a))
      Set.univ (J : Set (Fin n ⊕ Fin n)) l u := by
  classical
  ext p
  let x := centerScores (p+w₁)
  let d := centerScores (w₁-w₂)
  let a := descendingPairArrow s t
  have G (i : Fin n ⊕ Fin n) :
      dotPair (a i).realRoot x + pairLevels t d i =
      p (pairEdgeRight s t i)-p (pairEdgeLeft s t i)-
        ((if pairColor i then w₁ else w₂) (pairEdgeLeft s t i) -
          (if pairColor i then w₁ else w₂) (pairEdgeRight s t i)) := by
    rw [show dotPair (a i).realRoot = -pairRows s t i from descendingPairRows s t i,LinearMap.neg_apply]
    cases i with
    | inl i =>
      change -(x.val (s i.castSucc)-x.val (s i.succ)) + 0 =
        p (s i.succ)-p (s i.castSucc)-(w₁ (s i.castSucc)-w₁ (s i.succ))
      rw [centerScores_diff]
      simp only [Pi.add_apply]
      ring
    | inr i =>
      change -(x.val (t i.castSucc)-x.val (t i.succ)) +
        (d.val (t i.castSucc)-d.val (t i.succ)) =
        p (t i.succ)-p (t i.castSucc)-(w₂ (t i.castSucc)-w₂ (t i.succ))
      rw [centerScores_diff,centerScores_diff]
      simp only [Pi.add_apply,Pi.sub_apply]
      ring
  change ((refinesPoint s x ∧ refinesPoint t (x-d)) ∧ J ⊆ active (pairRows s t) (pairLevels t d) x) ∧
    p ∈ Set.pi Set.univ (fun i=>Icc (l i) (u i)) ↔ p ∈ _
  rw [← descendingPair_feasible s t d x,← descendingPair_active s t d x]
  simp only [clippedDifferenceFace,mem_ofPred_eq,mem_univ_pi,Set.mem_univ,true_implies,Finset.subset_iff,
    mem_activeConstraints,HalfspaceFeasible]
  constructor
  · rintro ⟨⟨H,K⟩,B⟩
    exact ⟨B,fun i=>by have W:=G i; linarith [H i],fun i hi=>by have W:=G i; linarith [K hi]⟩
  · rintro ⟨B,H,K⟩
    exact ⟨⟨fun i=>by have W:=G i; linarith [H i],fun i hi=>by have W:=G i; linarith [K i hi]⟩,B⟩

theorem some_box_captures_shifted_faces (w₁ w₂ : Fin (n+1) → ℝ) :
    ∃ R : ℝ, 0≤R ∧ ∀ s t : FinOrder (n+1), ∀ J : Finset (Fin n ⊕ Fin n),
      (PlusShiftedFace s t w₁ w₂ J).Nonempty →
      (PlusShiftedFace s t w₁ w₂ J ∩ Set.pi Set.univ (fun _=>Icc (-R) R)).Nonempty := by
  obtain ⟨R,hR,H⟩ := one_box_captures_finite_regions
    (fun z : FinOrder (n+1) × FinOrder (n+1) × Finset (Fin n ⊕ Fin n) =>
      PlusShiftedFace z.1 z.2.1 w₁ w₂ z.2.2)
  exact ⟨R,hR,fun s t J=>H (s,t,J)⟩

theorem shift_face_nonempty_from_normalized (s t : FinOrder (n+1)) (w₁ w₂ : Fin (n+1) → ℝ)
    (J : Finset (Fin n ⊕ Fin n))
    (h : ∃ x : RealZeroSum n, let d := centerScores (w₁-w₂)
      (refinesPoint s x ∧ refinesPoint t (x-d)) ∧ J ⊆ active (pairRows s t) (pairLevels t d) x) :
    (PlusShiftedFace s t w₁ w₂ J).Nonempty := by
  obtain ⟨x,hx⟩ := h
  refine ⟨x.val-w₁,?_⟩
  have E : centerScores ((x.val-w₁)+w₁) = x := by rw [sub_add_cancel,centerScores_normalized]
  simpa only [PlusShiftedFace,mem_ofPred_eq,E] using hx

#print axioms plusShiftedFace_clipped
#print axioms some_box_captures_shifted_faces
end KiwiLean.Speyer.Structure.Cells
