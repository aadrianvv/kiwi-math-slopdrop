import KiwiLean.R404.Dec25CorridorPolygonWall
import KiwiLean.R404.Dec25CorridorSeamGrid

/-! A microscopic straight polygonal side and its positive-width
approach strip: the regular-face/corner hypotheses of the wall estimate
are *constructed* here, including both endpoints. No macroscopic arm
is demanded anywhere inside the side for which a contact already exists. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Set
open scoped Classical

def flatSide (l h k:ℤ):Set Site:={z|l≤z.1 ∧ z.1≤h ∧ z.2=k}
def aboveStrip (l h k:ℤ)(r:ℕ):Set Site:=
  {z|l-(r:ℤ)≤z.1 ∧ z.1≤h+r ∧ k≤z.2 ∧ z.2≤k+r}
def flatFace (l k:ℤ)(r:ℕ){N:ℕ}(i:Fin N):PatchFace:=
  ⟨false,false,(l+(i.val:ℤ)*r,k)⟩
def sideFaces (l h k:ℤ)(r t N:ℕ):Finset PatchFace:=
  (Finset.univ.filter (fun i:Fin N=>l≤(flatFace l k r i).c.1-((t:ℤ)+2) ∧
                         (flatFace l k r i).c.1+(t+2)≤h)).image (flatFace l k r)
def sideEnds (l h k:ℤ):Finset Site:={(l,k),(h,k)}

theorem side_faces_count (l h k:ℤ)(r t N:ℕ):(sideFaces l h k r t N).card≤N :=
  Finset.card_image_le.trans ((Finset.card_filter_le ..).trans_eq (by simp))
theorem side_ends_count (l h k:ℤ):(sideEnds l h k).card≤2 :=by
  apply (Finset.card_insert_le ..).trans
  simp

/-- All faces returned by the cover really lie over the flat side, with
enough space that a same-sample three-arm comparison sees no endpoint. -/
theorem inside_sideFace {l h k:ℤ}{r t N:ℕ}{f:PatchFace}(hf:f∈sideFaces l h k r t N) :
    f.swap=false ∧ f.turn=false ∧ f.c.2=k ∧ l≤f.c.1-((t:ℤ)+2) ∧ f.c.1+(t+2)≤h:=by
  obtain ⟨i,mem,rfl⟩:=Finset.mem_image.mp hf
  exact ⟨rfl,rfl,rfl,(Finset.mem_filter.mp mem).2⟩

theorem segment_in_strip (l h k:ℤ)(r:ℕ):flatSide l h k ⊆ aboveStrip l h k r:=by
  rintro z ⟨a,b,c⟩
  change _ ∧ _ ∧ _ ∧ _
  omega

theorem literal_side_strip_cover {l h k:ℤ}{r t N:ℕ}(rp:0<r)
    (len:h<l+((N*r:ℕ):ℤ)){z:Site}(hit:z∈aboveStrip l h k r):
    (∃c∈sideEnds l h k,z∈boxAround c (t+2+r)) ∨
     ∃f∈sideFaces l h k r t N,f.o z∈boxAround f.c r ∧ f.o z∈upperHalf f.c :=by
  obtain ⟨xl,xh,yl,yh⟩:=hit
  have corner (a:ℤ)(me:(a,k)∈sideEnds l h k)
      (lo:a-((t:ℤ)+2+r)≤z.1)(hi:z.1≤a+(t+2+r)):
      ∃c∈sideEnds l h k,z∈boxAround c (t+2+r):=by
    refine ⟨(a,k),me,?_⟩
    rw [boxAround_eq_prod]
    change (a-((t+2+r:ℕ):ℤ)≤z.1 ∧ z.1≤a+((t+2+r:ℕ):ℤ)) ∧
      k-((t+2+r:ℕ):ℤ)≤z.2 ∧ z.2≤k+((t+2+r:ℕ):ℤ)
    push_cast
    omega
  have left:(l,k)∈sideEnds l h k:=Finset.mem_insert_self ..
  have right:(h,k)∈sideEnds l h k:=Finset.mem_insert_of_mem (by simp)
  by_cases a:z.1<l
  · exact Or.inl (corner l left (by omega) (by omega))
  by_cases b:h<z.1
  · exact Or.inl (corner h right (by omega) (by omega))
  obtain ⟨⟨j,i⟩,_,dist⟩:=row_cover (lo:=k) (hi:=k) (base:=l) (r:=r) (z:=(k,z.1)) (b:=false)
    rp rfl (by omega) ((le_of_not_gt b).trans_lt len)
  let f:=flatFace l k r i
  have dx:(f.c.1-(r:ℤ)≤z.1 ∧ z.1≤f.c.1+r):=by
    rw [boxAround_eq_prod] at dist
    exact dist.2
  by_cases g:l≤f.c.1-((t:ℤ)+2) ∧ f.c.1+(t+2)≤h
  · right
    refine ⟨f,Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,g⟩,rfl⟩,?_,?_⟩
    · change z∈boxAround f.c r
      rw [boxAround_eq_prod]
      exact ⟨dx,by change k-r≤z.2 ∧ z.2≤k+r;omega⟩
    exact yl
  rcases not_and_or.mp g with g|g
  · exact Or.inl (corner l left (by omega) (by omega))
  exact Or.inl (corner h right (by omega) (by omega))

#print axioms literal_side_strip_cover
#print axioms side_faces_count
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end
