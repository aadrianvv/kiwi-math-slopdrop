import KiwiLean.R404.Dec26BagSimilarityDiameter
import KiwiLean.R404.Dec25CorridorLiteralCCKRoom

/-! Exact samplewise relabeling of all finite connected components,
including the diameter-threshold equality case. Each occupied colour
component is matched as one set; no ordering or arbitrary matching,
continuum invariance or independence is assumed. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RimRead.CCKRoom
open Set Metric TopologicalSpace KiwiLean.R404.GPSRoom
open scoped Classical
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem roomBag_similar (e:Site≃Site)(A B:Set Site)(fa:A.Finite)(fb:B.Finite)
    (x y:Site→E)(c:E)(s d:ℝ)(sp:0<s)
    (in_room:∀i,i∈A ↔ e i∈B)
    (path:∀i j, Walk A i j↔Walk B (e i) (e j))
    (coord:∀i,y (e i)=dil c s (x i)):
    roomBag y B fb (s*d)=imageBag c s (roomBag x A fa d):=by
  have component_eq (i:Site):y '' component B (e i)=dil c s '' (x '' component A i):=by
    ext z
    constructor
    · rintro ⟨j,hj,rfl⟩
      obtain ⟨k,rfl⟩:=e.surjective j
      exact ⟨x k,⟨k,(path i k).mpr hj,rfl⟩,(coord k).symm⟩
    · rintro ⟨_,⟨j,hj,rfl⟩,rfl⟩
      exact ⟨e j,(path i j).mp hj,coord j⟩
  have big (i:Site):large x A d i↔large y B (s*d) (e i):=by
    simp only [large,component_eq,diam_dil_image c sp,mul_le_mul_iff_right₀ sp,in_room]
  ext P
  change (∃j:{z//large y B (s*d) z},piece y B fb (s*d) j=P) ↔
    ∃V∈Set.range (piece x A fa d),imagePiece c s V=P
  constructor
  · rintro ⟨⟨j,hj⟩,rfl⟩
    obtain ⟨i,rfl⟩:=e.surjective j
    let u:{z//large x A d z}:=⟨i,(big i).mpr hj⟩
    refine ⟨piece x A fa d u,⟨u,rfl⟩,?_⟩
    apply SetLike.ext'
    exact (component_eq i).symm
  · rintro ⟨_,⟨⟨i,hi⟩,rfl⟩,rfl⟩
    refine ⟨⟨e i,(big i).mp hi⟩,?_⟩
    apply SetLike.ext'
    exact component_eq i

#print axioms roomBag_similar
end KiwiLean.R404.Triangular.RimRead.CCKRoom
end
