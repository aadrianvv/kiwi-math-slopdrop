module

public import KiwiLean.SpeyerP2bcSupport.P2bTropicalMaximalSupport

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open KiwiLean.Speyer.Structure Matroid Set
open scoped Classical BigOperators

variable {E : Type} [Finite E]

theorem expected_double_face_unique_on_support (M : Matroid E) (w₁ w₂ p q : E→ℝ) {B : Set E}
    (hgen : LinearIndependent ℚ (fun i=>w₁ i-w₂ i))
    (hsize : zCard B+1=2*zRank M B)
    (hp : p∈tropicalFaceRegion M w₁ w₂ B B)
    (hq : q∈tropicalFaceRegion M w₁ w₂ B B) :
    ∀ i∈B,∀ j∈B,p i-q i=p j-q j := by
  suffices H : ∀ i∈B,∀ j∈B,¬p i-q i<p j-q j by
    intro i hi j hj
    exact le_antisymm (le_of_not_gt (H j hj i hi)) (le_of_not_gt (H i hi j hj))
  intro i hi j hj hij
  let banned (w : E→ℝ) : Set ℝ := Set.range (fun ij : E×E=>p ij.1+w ij.1-(q ij.2+w ij.2))
  have hf : (banned w₁ ∪ banned w₂).Finite := (Set.finite_range _).union (Set.finite_range _)
  have hn : (Ioo (p i-q i) (p j-q j) \ (banned w₁∪banned w₂)).Nonempty := by
    apply Set.Infinite.nonempty
    exact (Set.Ioo_infinite hij).sdiff hf
  obtain ⟨t,ht,htn⟩ := hn
  let A := {k | k∈B ∧ p k≤q k+t}
  let C := B\A
  have ha : A.Nonempty := ⟨i,hi,by linarith [ht.1]⟩
  have hc : C.Nonempty := ⟨j,hj,fun H=>by linarith [H.2,ht.2]⟩
  let r := tropicalMinShift 0 t p q
  have hr := tropicalFaceRegion_minShift M w₁ w₂ B B hp hq 0 t
  have rA (k : E) (hk : k∈A) : r k=p k := by
    simpa [r,tropicalMinShift] using min_eq_left hk.2
  have rC (k : E) (hk : k∈C) : r k=q k+t := by
    have H : q k+t≤p k := le_of_lt (not_le.mp (fun h=>hk.2 ⟨hk.1,h⟩))
    simp [r,tropicalMinShift,min_eq_right H]
  have dom (w : E→ℝ) (hw : t∉banned w) :
      Disjoint ((fun k=>r k+w k) '' A) ((fun k=>r k+w k) '' C) := by
    refine Set.disjoint_left.mpr ?_
    rintro z ⟨a,ha,ha'⟩ ⟨c,hc,hc'⟩
    change r a+w a=z at ha'
    change r c+w c=z at hc'
    rw [rA a ha] at ha'
    rw [rC c hc] at hc'
    apply hw
    exact ⟨(a,c),by change p a+w a-(q c+w c)=t; linarith⟩
  have hAC : A∪C=B := by
    ext x; constructor
    · rintro (h|h) <;> exact h.1
    · intro h
      by_cases hh : x∈A
      · exact Or.inl hh
      · exact Or.inr ⟨h,hh⟩
  have dh : Disjoint A C := Set.disjoint_left.mpr (fun _ x y=>y.2 x)
  have countB : zCard A+zCard C=zCard B := by
    simp only [zCard_ncard]
    exact_mod_cast show A.ncard+C.ncard=B.ncard by rw [← Set.ncard_union_eq dh,hAC]
  let a := fun k=>r k+w₁ k
  let b := fun k=>r k+w₂ k
  have split (f : E→ℝ) (H : Disjoint (f '' A) (f '' C)) :
      zCard (f '' A)+zCard (f '' C)=zCard (f '' B) := by
    simp only [zCard_ncard]
    exact_mod_cast show (f '' A).ncard+(f '' C).ncard=(f '' B).ncard by
      rw [← Set.ncard_union_eq H,←Set.image_union,hAC]
  have hA := tropical_two_levels_card_bound a b ha (by
    convert hgen.comp Subtype.val (Subtype.val_injective : Function.Injective (Subtype.val : A→E)) using 1
    funext k; dsimp [a,b]; ring)
  have hC := tropical_two_levels_card_bound a b hc (by
    convert hgen.comp Subtype.val (Subtype.val_injective : Function.Injective (Subtype.val : C→E)) using 1
    funext k; dsimp [a,b]; ring)
  have hU := split a (dom w₁ (fun H=>htn (Or.inl H)))
  have hV := split b (dom w₂ (fun H=>htn (Or.inr H)))
  have hL : zCard (a '' B)≤zRank M B := tropical_label_values_bound M w₁ r hr.1
  have hR : zCard (b '' B)≤zRank M B := tropical_label_values_bound M w₂ r hr.2
  omega

#print axioms expected_double_face_unique_on_support
end KiwiLean.Speyer.Structure.Penultimate
