import KiwiLean.R404.Dec23GPSLocalImportant
import KiwiLean.R404.Dec23ClockSquareCore
import KiwiLean.R404.Dec23EuclideanMaxRadius

/-! Fixed physical circular annulus, centered at *any* macroscopic location,
so its center need not be a mesh point at every mesh. Exact closed hexagonal
cells, including tangencies; a marked site's center color is never read. -/
noncomputable section
open Real Set Function MeasureTheory Filter
open scoped ENNReal Classical
namespace KiwiLean.R404.Triangular.GPSLocal
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel KiwiLean.R398.Arm.Transform.Stop.Peel.PrimitiveTile Clock
namespace Absolute

def rim (d:ℂ) (v:ℝ):Set Site:={z|∃y∈tile z,‖d+y‖=v}
def far (d:ℂ) (v:ℝ):Set Site:={z|∃y∈tile z,v≤‖d+y‖}

private theorem stayed {s:Site} {d y:ℂ} {v:ℝ} (hy:y∈tile s) (lo:‖d+y‖≤v) (miss:s∉rim d v):
    ∀u∈tile s,‖d+u‖<v :=by
  intro u hu;by_contra! hi
  have ivt:Icc (‖d+y‖) (‖d+u‖) ⊆ (fun a:ℂ=>‖d+a‖) '' tile s:=
    (tile_convex s).isPreconnected.intermediate_value hy hu (continuous_const.add continuous_id).norm.continuousOn
  exact miss (ivt ⟨lo,hi⟩)

private theorem crop {s t:Site} {V:Set Site} {d:ℂ} {v:ℝ} (near:‖d+center s‖≤v)
    (W:Walk V s t) (outside:t∈far d v):∃x∈rim d v,Walk V s x:=by
  by_contra absent
  have H (z:Site) (P:Walk V s z):∀y∈tile z,‖d+y‖<v:=by
    obtain ⟨start,walk⟩:=P
    induction walk with
    | refl => exact stayed (center_tile _) near (fun bad=>absent ⟨s,bad,Walk.refl start⟩)
    | @tail a b prev step ih =>
      have l:=middle_tile step.1
      have m:middle a b∈tile b:=by
        rw [show middle a b=middle b a by unfold middle;rw [add_comm]];exact middle_tile (adjacent_symm step.1)
      exact stayed m (ih _ l).le (fun bad=>absent ⟨b,bad,⟨start,prev.tail step⟩⟩)
  obtain ⟨y,hy,ge⟩:=outside;exact ge.not_gt (H t W y hy)

theorem first_contact {d:ℂ} {v:ℝ} (deep:‖d‖+1≤v): alternating (rim d v)=alternating (far d v):=by
  apply Subset.antisymm
  · apply alternating_mono;rintro z ⟨y,hy,eq⟩;exact ⟨y,hy,eq.ge⟩
  · rintro w ⟨A⟩;refine ⟨{A with reaches:=?_}⟩
    intro n;obtain ⟨u,hu,P⟩:=A.reaches n
    apply crop _ P hu
    calc _≤‖d‖+‖center (neighbor (A.direction n))‖:=norm_add_le _ _
         _≤‖d‖+1:=add_le_add_right ((center_norm _).trans_le (neighbor_near _)) _
         _≤v:=deep

theorem upper_target {d:ℂ} {v:ℝ} {z:Site} (h:v+‖d‖≤euclideanRadius z):z∈far d v:=by
  refine ⟨center z,center_tile z,?_⟩
  have lower:‖center z‖≤‖d+center z‖+‖d‖:=by simpa only [add_sub_cancel_left] using norm_sub_le (d+center z) d
  rw [center_norm] at lower;linarith only [lower,h]

theorem lower_target {d:ℂ} {v:ℝ} {z:Site} (hit:z∈far d v):v-‖d‖-1≤euclideanRadius z:=by
  obtain ⟨y,yz,ge⟩:=hit
  have H:=dist_triangle y (center z) 0;rw [dist_zero_right,dist_zero_right,center_norm] at H
  linarith only [ge,norm_add_le d y,H,tile_bound yz]

def important (i:Site) (d:ℂ) (v:ℝ):Set Config:=shiftConfig i ⁻¹' alternating (rim d v)

theorem measurable_important {i:Site} {d:ℂ} {v:ℝ} (deep:‖d‖+1≤v):MeasurableSet (important i d v):=by
  unfold important;rw [first_contact deep]
  exact (measurePreserving_shiftConfig critical i).measurable (measurable_alternating
    (show 0≤v+‖d‖ by linarith only [deep,norm_nonneg d]) (fun _ hz=>upper_target hz))

/-- The selected four-arm sites lie strictly between two original local
physical importance scales. In particular large-scale contenders are never
lost, and every retained switch is eligible for the surgical smaller disk. -/
theorem local_sandwich {i:Site} {d:ℂ} {v:ℝ} {s t:ℕ} (deep:‖d‖+1≤v) (s1:1≤s)
    (inner:2*(s:ℝ)<v-‖d‖-1) (outer:2*(v+‖d‖)≤(t:ℝ)) :
    {w:Config|physicalArms i t w} ⊆ important i d v ∧ important i d v ⊆ {w:Config|physicalArms i s w}:=by
  unfold important;rw [first_contact deep];constructor
  · rintro w ⟨A,_⟩;refine ⟨{A with reaches:=?_}⟩
    intro n;obtain ⟨z,farz,P⟩:=A.reaches n
    change latticeDist 0 z=t at farz
    have e:siteRadius z=t:=by simpa only [latticeDist,sub_zero] using farz
    have l:=latticeRadius_le_twice_euclidean z;rw [e] at l
    exact ⟨z,upper_target (by linarith only [l,outer]),P⟩
  · rintro w ⟨A⟩
    have clips (n:Fin 4):∃z,latticeDist 0 z=s ∧
        Walk (A.region n∩boxAround 0 s) (neighbor (A.direction n)) z:=by
      obtain ⟨z,hit,P⟩:=A.reaches n
      apply walk_first_hit_radius_prefix P ((adjacent_latticeDist_le_one (neighbor_adjacent _)).trans s1)
      intro mem
      have zle:siteRadius z≤s:=by simpa only [latticeDist,sub_zero] using (show latticeDist 0 z≤s from mem)
      have zreal:(siteRadius z:ℝ)≤s:=by exact_mod_cast zle
      linarith only [inner,lower_target hit,euclideanRadius_le_two_siteRadius z,zreal]
    refine ⟨⟨A.direction,A.ordered,A.first,fun n=>A.region n∩boxAround 0 s,?_,?_,clips⟩,fun _=>inter_subset_right⟩
    · exact fun _ _ ne=>(A.disjoint ne).mono inter_subset_left inter_subset_left
    · exact fun n _ h=>A.colored n _ h.1

#print axioms first_contact
#print axioms local_sandwich
end Absolute
end KiwiLean.R404.Triangular.GPSLocal
