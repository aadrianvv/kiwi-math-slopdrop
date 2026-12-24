import KiwiLean.R404.Dec24BoundaryMetricSource
import Mathlib.Topology.Order.ProjIcc
/-! Fixing the four marked corners in GPS Definition 2.1 suffices:
every such square homeomorphism carries each boundary side onto itself.
This removes the possible difference between “fix the corners” and
the side-preservation condition in the one-sided guard. -/
noncomputable section
namespace KiwiLean.R404.GPSBoundary
open Set Topology GPSQuad
abbrev FaceId := Bool × Bool
def coordinate (s : Bool) (z : StdSquare) : Horiz := if s then z.2 else z.1
def face (i : FaceId) : Set StdSquare := {z | coordinate i.1 z = horizontalEnd i.2}
def param (i : FaceId) (x : Horiz) : StdSquare :=
  if i.1 then (x,horizontalEnd i.2) else (horizontalEnd i.2,x)
theorem face_closed (i : FaceId) : IsClosed (face i) := by
  rcases i with ⟨s,b⟩;cases s
  · exact isClosed_eq continuous_fst continuous_const
  · exact isClosed_eq continuous_snd continuous_const
theorem param_continuous (i : FaceId) : Continuous (param i) := by
  rcases i with ⟨s,b⟩;cases s
  · exact continuous_const.prodMk continuous_id
  · exact continuous_id.prodMk continuous_const
theorem mem_frame_iff_face (z : StdSquare) : z∈frame ↔ ∃ i:FaceId,z∈face i := by
  constructor
  · rintro (h|h|h|h)
    · exact ⟨(false,false),Subtype.ext h⟩
    · exact ⟨(false,true),Subtype.ext h⟩
    · exact ⟨(true,false),Subtype.ext h⟩
    · exact ⟨(true,true),Subtype.ext h⟩
  · rintro ⟨⟨a,b⟩,h⟩;cases a <;> cases b
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr (Or.inl (congrArg Subtype.val h))
    · exact Or.inr (Or.inr (Or.inl (congrArg Subtype.val h)))
    · exact Or.inr (Or.inr (Or.inr (congrArg Subtype.val h)))

def IsCorner (z : StdSquare) := ∃ a b,z=corner a b

private def coordPlane (s : Bool) (z : StdSquare) : ℂ :=
  ⟨(coordinate s z:ℝ),(coordinate (!s) z:ℝ)⟩
private theorem coordPlane_cont (s : Bool) : Continuous (coordPlane s) := by
  cases s
  · exact Complex.equivRealProdCLM.symm.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
  · exact Complex.equivRealProdCLM.symm.continuous.comp ((continuous_subtype_val.comp continuous_snd).prodMk (continuous_subtype_val.comp continuous_fst))
private theorem coordPlane_inj (s : Bool) : Function.Injective (coordPlane s) := by
  intro a b eq
  cases s
  · exact Prod.ext (Subtype.ext (congrArg Complex.re eq)) (Subtype.ext (congrArg Complex.im eq))
  · exact Prod.ext (Subtype.ext (congrArg Complex.im eq)) (Subtype.ext (congrArg Complex.re eq))
theorem frame_preimage (h : StdSquare ≃ₜ StdSquare) {p : StdSquare} (hp : h p∈frame) : p∈frame := by
  obtain ⟨⟨s,b⟩,edge⟩ := (mem_frame_iff_face _).mp hp
  let f : C(StdSquare,ℂ) := ⟨coordPlane s ∘ h,(coordPlane_cont s).comp h.continuous⟩
  have inj : Function.Injective f := (coordPlane_inj s).comp h.injective
  change coordinate s (h p) = horizontalEnd b at edge
  cases b
  · let nf : C(StdSquare,ℂ) := ⟨fun z=>-f z,f.continuous.neg⟩
    apply max_only_on_frame nf ((neg_injective : Function.Injective (fun w:ℂ=>-w)).comp inj)
    intro z;change -((coordinate s (h z)):ℝ) ≤ -((coordinate s (h p)):ℝ)
    rw [edge];exact neg_le_neg (coordinate s (h z)).2.1
  · apply max_only_on_frame f inj
    intro z;change ((coordinate s (h z)):ℝ) ≤ ((coordinate s (h p)):ℝ)
    rw [edge];exact (coordinate s (h z)).2.2

theorem frame_image (h : StdSquare ≃ₜ StdSquare) : h '' frame = frame := by
  ext x
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact frame_preimage h.symm (by simpa only [h.symm_apply_apply] using hw)
  · intro hx;exact ⟨h.symm x,frame_preimage h ((h.apply_symm_apply x).symm ▸ hx),h.apply_symm_apply x⟩

private theorem fixed_end_ne (b : Bool) : horizontalEnd (!b) ≠ horizontalEnd b := by
  cases b <;> intro eq <;> have v := congrArg Subtype.val eq <;> norm_num [horizontalEnd] at v

theorem corner_of_two_faces {i j : FaceId} (ne : i≠j) {z : StdSquare} (a : z∈face i) (b : z∈face j) : IsCorner z := by
  rcases i with ⟨u,n⟩;rcases j with ⟨v,m⟩
  change coordinate u z = horizontalEnd n at a
  change coordinate v z = horizontalEnd m at b
  cases u <;> cases v
  · cases n <;> cases m
    · exact False.elim (ne rfl)
    · exact False.elim (fixed_end_ne true (a.symm.trans b))
    · exact False.elim (fixed_end_ne false (a.symm.trans b))
    · exact False.elim (ne rfl)
  · exact ⟨n,m,Prod.ext a b⟩
  · exact ⟨m,n,Prod.ext b a⟩
  · cases n <;> cases m
    · exact False.elim (ne rfl)
    · exact False.elim (fixed_end_ne true (a.symm.trans b))
    · exact False.elim (fixed_end_ne false (a.symm.trans b))
    · exact False.elim (ne rfl)

private theorem image_one_face {A : Type*} [TopologicalSpace A] [PreconnectedSpace A] [Nonempty A]
    (f : C(A,StdSquare)) (bound : ∀ a,f a∈frame) (notCorner : ∀ a,¬IsCorner (f a)) :
    ∃ i : FaceId,∀ a, f a∈face i := by
  let a := Classical.arbitrary A
  obtain ⟨i,hi⟩ := (mem_frame_iff_face _).mp (bound a)
  let U := f ⁻¹' face i
  have cls : IsClosed U := (face_closed i).preimage f.continuous
  have E : Uᶜ = ⋃ j : {k:FaceId // k≠i}, f ⁻¹' face j.val := by
    ext x;constructor
    · intro out
      obtain ⟨j,hj⟩ := (mem_frame_iff_face _).mp (bound x)
      exact mem_iUnion.mpr ⟨⟨j,fun eq=>out (show f x∈face i from eq ▸ hj)⟩,hj⟩
    · intro w inside
      obtain ⟨j,hj⟩ := mem_iUnion.mp w
      exact notCorner x (corner_of_two_faces j.2 hj inside)
  have both : IsClopen U := ⟨cls,isClosed_compl_iff.mp (E ▸ isClosed_iUnion_of_finite (fun j=>(face_closed j.val).preimage f.continuous))⟩
  refine ⟨i,fun x=>?_⟩
  change x∈U
  rw [both.eq_univ ⟨a,hi⟩];exact mem_univ x

theorem fixed_corner_maps_left_or_right (h : StdSquare ≃ₜ StdSquare) (fixed : ∀ a b,h (corner a b)=corner a b)
    (b : Bool) : MapsTo h (markSide b) (markSide b) := by
  let A := Ioo (0:ℝ) 1
  let : PreconnectedSpace A := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  let : Nonempty A := ⟨⟨1/2,by constructor <;> norm_num⟩⟩
  let path : ℝ → StdSquare := fun x=>h (horizontalEnd b,projIcc 0 1 zero_le_one x)
  have cp : Continuous path := h.continuous.comp (continuous_const.prodMk (continuous_projIcc))
  let p : C(A,StdSquare) := ⟨path ∘ Subtype.val,cp.comp continuous_subtype_val⟩
  have bd (x:A) : p x∈frame := by
    apply frame_preimage h.symm
    change h.symm (h _)∈frame
    rw [h.symm_apply_apply]
    exact side_in_frame b (mem_range_self _)
  have nc (x:A) : ¬IsCorner (p x) := by
    rintro ⟨c,d,e⟩
    have H := h.injective (e.trans (fixed c d).symm)
    have E := congrArg (fun z:StdSquare=>(z.2:ℝ)) H
    change ((projIcc 0 1 zero_le_one x.val:Horiz):ℝ)=(horizontalEnd d:ℝ) at E
    rw [projIcc_of_mem _ ⟨x.2.1.le,x.2.2.le⟩] at E
    cases d
    · exact x.2.1.ne' E
    · exact x.2.2.ne E
  obtain ⟨i,support⟩ := image_one_face p bd nc
  have closed : IsClosed (path ⁻¹' face i) := (face_closed i).preimage cp
  have cover : Icc (0:ℝ) 1 ⊆ path ⁻¹' face i := by
    rw [←closure_Ioo (zero_ne_one: (0:ℝ)≠1)]
    exact closure_minimal (fun x hx=>support ⟨x,hx⟩) closed
  have all (t:Horiz) : h (horizontalEnd b,t) ∈ face i := by
    have e := cover t.2
    simpa only [mem_preimage,path,projIcc_of_mem _ t.2] using e
  have ends (c:Bool) : corner b c∈face i := fixed b c ▸ all (horizontalEnd c)
  rcases i with ⟨s,d⟩
  cases s
  · rintro _ ⟨t,rfl⟩
    change _ ∈ Set.range _
    refine ⟨(h (horizontalEnd b,t)).2,Prod.ext ?_ rfl⟩
    exact (show horizontalEnd b = horizontalEnd d from ends false).trans (all t).symm
  · exact False.elim (fixed_end_ne false ((show horizontalEnd true=horizontalEnd d from ends true).trans
      (show horizontalEnd false=horizontalEnd d from ends false).symm))

theorem fixed_corner_marked_onto (h : StdSquare ≃ₜ StdSquare) (fixed : ∀ a b,h (corner a b)=corner a b)
    (b:Bool) : h '' markSide b=markSide b := by
  apply Subset.antisymm (fixed_corner_maps_left_or_right h fixed b).image_subset
  intro z hz
  have back (a c:Bool) : h.symm (corner a c)=corner a c := by
    calc h.symm (corner a c) = h.symm (h (corner a c)) := congrArg h.symm (fixed a c).symm
         _ = _ := h.symm_apply_apply _
  exact ⟨h.symm z,fixed_corner_maps_left_or_right h.symm back b hz,h.apply_symm_apply _⟩

def ofCornerFixed (h : StdSquare ≃ₜ StdSquare) (fixed : ∀ a b,h (corner a b)=corner a b) : Admissible :=
  ⟨h,fixed,frame_image h,fixed_corner_marked_onto h fixed⟩
#print axioms ofCornerFixed
end KiwiLean.R404.GPSBoundary
