import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.MetricSpace.Pseudo.Constructions

/-! Any compact subset of an arbitrary plane chart has a two-sided
physical buffer approximable by finitely many axis squares. No boundary
rectifiability or negligible area is used. The same three finite covers
can be used for a whole microscopic color experiment. -/
noncomputable section
namespace KiwiLean.R404.GPSRoom
open Metric Set Filter
open scoped Topology Classical
variable {E:Type*} [MetricSpace E]

abbrev Pixel := (ℝ×ℝ) × ℝ
def pixelUnion (ax:E ≃ₜ (ℝ×ℝ))(F:Finset Pixel):Set E :=
  ⋃ j∈F, ax ⁻¹' ball j.1 j.2

theorem mem_pixel (v x:ℝ×ℝ) (r:ℝ) :
    x∈ball v r ↔ v.1-r<x.1 ∧ x.1<v.1+r ∧ v.2-r<x.2 ∧ x.2<v.2+r := by
  rw [mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq]
  rw [abs_lt,abs_lt]
  constructor
  · rintro ⟨⟨a,b⟩,c,d⟩
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · rintro ⟨a,b,c,d⟩
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem pixelUnion_open (ax:E ≃ₜ (ℝ×ℝ))(F:Finset Pixel):IsOpen (pixelUnion ax F) :=
  isOpen_biUnion (fun _ _=>isOpen_ball.preimage ax.continuous)

theorem compact_pixel_cover (ax:E ≃ₜ (ℝ×ℝ)) {K U:Set E}(kc:IsCompact K)(uo:IsOpen U)(ku:K⊆U) :
    ∃ F:Finset Pixel, (∀j∈F,0<j.2) ∧ K⊆pixelUnion ax F ∧ pixelUnion ax F⊆U := by
  have op:=ax.isOpenMap U uo
  have neigh (x:K):∃r:ℝ,0<r ∧ ball (ax x.val) r ⊆ ax '' U :=
    isOpen_iff.mp op _ (mem_image_of_mem _ (ku x.property))
  choose r rp good using neigh
  let box (x:K):= ax ⁻¹' ball (ax x.val) (r x)
  obtain ⟨F,inside⟩:=kc.elim_finite_subcover box (fun _ => isOpen_ball.preimage ax.continuous)
    (fun z hz=>mem_iUnion.mpr ⟨⟨z,hz⟩,mem_ball_self (rp _)⟩)
  let each(x:K):Pixel:=(ax x.val,r x)
  refine ⟨F.image each,?_,?_,?_⟩
  · intro j hj
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hj
    exact rp _
  · intro z hz
    obtain ⟨x,hx,hz⟩:=mem_iUnion₂.mp (inside hz)
    exact mem_iUnion₂.mpr ⟨each x,Finset.mem_image_of_mem _ hx,hz⟩
  · intro z hz
    obtain ⟨j,hj,hz⟩:=mem_iUnion₂.mp hz
    obtain ⟨x,_,rfl⟩:=Finset.mem_image.mp hj
    obtain ⟨p,hp,e⟩:=good x hz
    exact ax.injective e ▸ hp

theorem compact_pixel_buffer (ax:E ≃ₜ (ℝ×ℝ)) {K:Set E}(kc:IsCompact K){r:ℝ}(rp:0<r) :
    ∃ F:Finset Pixel, ∃ d:ℝ,0<d ∧ (∀j∈F,0<j.2) ∧
      thickening d K ⊆ pixelUnion ax F ∧ thickening d (pixelUnion ax F) ⊆ thickening r K := by
  have half:0<r/2:=by positivity
  obtain ⟨F,fr,kf,fk⟩:=compact_pixel_cover ax kc isOpen_thickening (self_subset_thickening half K)
  obtain ⟨e,ep,incl⟩:=kc.exists_thickening_subset_open (pixelUnion_open ax F) kf
  refine ⟨F,min e (r/2),lt_min ep half,fr,(thickening_mono (min_le_left ..) _).trans incl,?_⟩
  intro z hz
  obtain ⟨v,hv,zv⟩:=mem_thickening_iff.mp hz
  obtain ⟨u,hu,vu⟩:=mem_thickening_iff.mp (fk hv)
  refine mem_thickening_iff.mpr ⟨u,hu,?_⟩
  have zs:=zv.trans_le (min_le_right ..)
  linarith only [dist_triangle z v u,zs,vu]

#print axioms mem_pixel
#print axioms compact_pixel_buffer
end KiwiLean.R404.GPSRoom
end
