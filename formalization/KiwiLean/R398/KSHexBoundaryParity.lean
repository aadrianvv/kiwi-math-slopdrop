import KiwiLean.R398.KSHexBoundaryLabels
import KiwiLean.R398.KSHexWireProjection

/-! # Exact four boundary disorders from the exterior arc colors
At a triangle the boundary offset is the difference of three exterior
colors and telescopes. At a side midpoint its two halves cancel unless
they are labeled by the opposite adjacent arcs at a mark. -/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex

open Set Real Cardy Boundary KiwiLean.R404.Triangular
open scoped BigOperators Classical
noncomputable section

namespace ArcLabels

variable {V : Set Site} [Finite V] (L : ArcLabels V)

theorem offset_boundary_triangle {x : Vertex V} {t : Tri} (hx : x.val=Sum.inl t) :
    (graph V).boundary L.offset x=0 := by
  rw [tri_boundary hx]
  by_cases existsCut : ∃ e : Edge V, triAt e.val=t ∧ exposedMid V e.val.1
  · obtain ⟨e,he,heCut⟩ := existsCut
    let c := hue (L.tag e)
    let coeff (w : Site) : ZMod 2 := if w∈V then 0 else c
    have formula (i : Fin 3) : fullBits L.offset (sideAt t i,t.2) =
        coeff (face₀ (sideAt t i))+coeff (face₁ (sideAt t i)) := by
      by_cases aa : face₀ (sideAt t i)∈V <;> by_cases bb : face₁ (sideAt t i)∈V
      · let f : Edge V := half (Or.inl aa) t.2
        have no : ¬exposedMid V (sideAt t i) := by
          rintro ⟨b,_,h⟩
          cases b
          · exact h bb
          · exact h aa
        rw [fullBits_active _ (Or.inl aa)]
        change L.offset f=_
        simp [offset,no,coeff,aa,bb,f,half]
      · let f : Edge V := half (Or.inl aa) t.2
        have cut : exposedMid V (sideAt t i) := ⟨false,aa,bb⟩
        have eq := L.tri_same f e ((triAt_sideAt t i).trans he.symm) cut heCut
        rw [fullBits_active _ (Or.inl aa)]
        change L.offset f=_
        unfold offset
        rw [ite_eq_left (show exposedMid V f.val.1 from cut)]
        simp [coeff,aa,bb,c,eq]
      · let f : Edge V := half (Or.inr bb) t.2
        have cut : exposedMid V (sideAt t i) := ⟨true,bb,aa⟩
        have eq := L.tri_same f e ((triAt_sideAt t i).trans he.symm) cut heCut
        rw [fullBits_active _ (Or.inr bb)]
        change L.offset f=_
        unfold offset
        rw [ite_eq_left (show exposedMid V f.val.1 from cut)]
        simp [coeff,aa,bb,c,eq]
      · rw [fullBits_inactive _ (not_or.mpr ⟨aa,bb⟩)]
        simp only [coeff,ite_eq_right aa,ite_eq_right bb,ZModModule.add_self]
    have zero (u v w : ZMod 2) : (u+v)+(u+w)+(v+w)=0 := by
      calc
        _ = (u+u)+(v+v)+(w+w) := by abel
        _ = _ := by simp only [ZModModule.add_self]
    rw [Fin.sum_univ_three,formula,formula,formula]
    obtain ⟨p,b⟩ := t
    cases b
    · simpa [sideAt,face₀,face₁] using zero (coeff p) (coeff (p+east)) (coeff (p+north))
    · simpa [sideAt,sideShift,face₀,face₁,add_comm,add_assoc,add_left_comm] using
        zero (coeff (p+east+north)) (coeff (p+east)) (coeff (p+north))
  · apply Finset.sum_eq_zero
    intro i _
    by_cases active : Active V (sideAt t i)
    · rw [fullBits_active _ active]
      simp only [offset,ite_eq_right (show ¬exposedMid V (sideAt t i) from fun h =>
        existsCut ⟨half active t.2,triAt_sideAt t i,h⟩)]
    · exact fullBits_inactive _ active

theorem offset_at_exposed_mid {m : Mid} (h : Active V m) (exposed : exposedMid V m) :
    (graph V).boundary L.offset (middleVertex h) =
      hue (L.tag (half h false))+ hue (L.tag (half h true)) := by
  rw [mid_boundary]
  simp [offset,half,exposed]

theorem offset_at_internal_mid {m : Mid} (h : Active V m) (inside : ¬ exposedMid V m) :
    (graph V).boundary L.offset (middleVertex h)=0 := by
  rw [mid_boundary]
  simp [offset,half,inside]

end ArcLabels

namespace MarkedBoundary

variable {V : Set Site} [Finite V] {D : Pointed V} {z : Triple} (M : MarkedBoundary D z)
    (w : SC.Wide z)

def HalfTagsJump : Prop :=
  ∀ i : Fin 4, rawTag D z (half (exposed_active (M.exposed i)) false) ≠
    rawTag D z (half (exposed_active (M.exposed i)) true)

theorem offset_marks_mid {m : Mid} (h : Active V m) (jumps : M.HalfTagsJump) :
    (graph V).boundary (M.labels w).offset (middleVertex h)=1 ↔ m∈Set.range M.mid := by
  by_cases mark : m∈Set.range M.mid
  · obtain ⟨i,rfl⟩ := mark
    rw [(M.labels w).offset_at_exposed_mid h (M.exposed i)]
    change hue (rawTag D z (half h false))+hue (rawTag D z (half h true))=1 ↔ _
    have a := M.tag_mid_marked (M.exposed i) w (e := half h false) rfl
    have b := M.tag_mid_marked (M.exposed i) w (e := half h true) rfl
    have diff := jumps i
    refine ⟨fun _ => Set.mem_range_self i,fun _ => ?_⟩
    rcases a with a|a <;> rcases b with b|b
    · exact (diff (a.trans b.symm)).elim
    · rw [a,b]
      fin_cases i <;> rfl
    · rw [a,b]
      fin_cases i <;> rfl
    · exact (diff (a.trans b.symm)).elim
  · have zero : (graph V).boundary (M.labels w).offset (middleVertex h)=0 := by
      by_cases exposed : exposedMid V m
      · rw [(M.labels w).offset_at_exposed_mid h exposed]
        have eq := M.tag_mid_unmarked (e := half h false) (f := half h true) exposed exposed rfl
          (fun i eq => mark ⟨i,eq.symm⟩)
        change hue (rawTag D z (half h false))+hue (rawTag D z (half h true))=0
        rw [eq,ZModModule.add_self]
      · exact (M.labels w).offset_at_internal_mid h exposed
    simp [zero,mark]

theorem exact_disorders {A : Anchors V} {m : Mid} (h : A.Good m)
    (a : ∀ i : Fin 3, M.mid i.castSucc=A.mid i) (b : M.mid 3=m)
    (jumps : M.HalfTagsJump) :
    (graph V).boundary (M.labels w).offset = namedMarks A.vertex (middleVertex h.1) := by
  funext x
  have marks_iff : namedMarks A.vertex (middleVertex h.1) x=1 ↔
      x∈Set.range A.vertex∪{middleVertex h.1} :=
    namedMarks_eq_one (A.geometry h).injective (A.geometry h).outside x
  have leftRight : (graph V).boundary (M.labels w).offset x=1 ↔
      x∈Set.range A.vertex∪{middleVertex h.1} := by
    cases eq : x.val with
    | inl t =>
      rw [(M.labels w).offset_boundary_triangle eq]
      constructor
      · exact fun h => (zero_ne_one h).elim
      rintro (⟨i,hh⟩|hh)
      · have val := congrArg Subtype.val hh
        rw [eq] at val
        change Sum.inr _ = Sum.inl t at val
        cases val
      · change x=middleVertex h.1 at hh
        have val := congrArg Subtype.val hh
        rw [eq] at val
        change Sum.inl t=Sum.inr _ at val
        cases val
    | inr n =>
      have active : Active V n := by
        obtain ⟨e,hh⟩ := vertex_has_incident x
        have eq' := (incident_at_mid eq).mp hh
        exact eq' ▸ e.property
      rw [show x=middleVertex active from Subtype.ext eq,M.offset_marks_mid w active jumps]
      constructor
      · rintro ⟨i,hi⟩
        refine (Fin.lastCases (motive := fun q => M.mid q=n →
          middleVertex active∈Set.range A.vertex∪{middleVertex h.1}) ?_ (fun j => ?_) i) hi
        · intro hn
          exact Or.inr (by apply Subtype.ext;exact congrArg Sum.inr (hn.symm.trans b))
        · intro hn
          exact Or.inl ⟨j,Subtype.ext (congrArg Sum.inr ((a j).symm.trans hn))⟩
      rintro (⟨i,hh⟩|hh)
      · refine ⟨i.castSucc,(a i).trans (middleVertex_inj hh)⟩
      · refine ⟨3,b.trans (middleVertex_inj hh).symm⟩
  rcases HalfGraph.bit_cases ((graph V).boundary (M.labels w).offset x) with l|l <;>
    rcases HalfGraph.bit_cases (namedMarks A.vertex (middleVertex h.1) x) with r|r
  · exact l.trans r.symm
  · exact (zero_ne_one (l.symm.trans (leftRight.mpr (marks_iff.mp r)))).elim
  · exact (zero_ne_one (r.symm.trans (marks_iff.mpr (leftRight.mp l)))).elim
  · exact l.trans r.symm

def fourColorWithLabels (dom : Domain V) {A : Anchors V} {m : Mid} (h : A.Good m)
    (a : ∀ i : Fin 3, M.mid i.castSucc=A.mid i) (b : M.mid 3=m)
    (jumps : M.HalfTagsJump) :
    (V → ZMod 2) ≃ LoopFibre (graph V) (namedMarks A.vertex (middleVertex h.1)) :=
  (colorEvenEquiv dom).trans (toggleEquiv (graph V) (M.labels w).offset
    (by rw [zero_add,M.exact_disorders w h a b jumps]))

theorem fourColorWithLabels_bits (dom : Domain V) {A : Anchors V} {m : Mid} (h : A.Good m)
    (a : ∀ i : Fin 3, M.mid i.castSucc=A.mid i) (b : M.mid 3=m) (jumps : M.HalfTagsJump)
    (χ : V → ZMod 2) : (M.fourColorWithLabels w dom h a b jumps χ).val=(M.labels w).bits χ :=
  (M.labels w).bits_eq.symm

#print axioms ArcLabels.offset_boundary_triangle
#print axioms exact_disorders
#print axioms fourColorWithLabels_bits

end MarkedBoundary
end
end KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex
