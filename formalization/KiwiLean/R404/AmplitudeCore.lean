import KiwiLean.R404.AmplitudeCycle
import KiwiLean.R404.FillLimit

/-! # Exact localization of the marked pivotal at the root -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle.Amplitude
open Real MeasureTheory Set Filter KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Topology
open GPSLocal GPSLocal.Splice GPSPlane.Cutoff.Moment GPSPlane.Cutoff.Moment.Fill GPSMarks
open scoped Classical
variable {Q : Quad} {t s r : ℕ} {u v w : Config}

structure Space (Q : Quad) (t : ℕ) : Prop where
  room : boxAround 0 (t+1) ⊆ Q.sites
  off : Disjoint (boxAround 0 (t+1)) (Q.source ∪ Q.target)

theorem space (marked : MarkedQuad Q)
    (room : 2*(((t+1:ℕ):ℝ))+1 ≤ radius Q.sites / 1024) : Space Q t := by
  obtain ⟨V,dom,D,z,_,_,rfl⟩ := marked
  change 2*(((t+1:ℕ):ℝ))+1 ≤ radius V / 1024 at room
  constructor
  · intro x hx
    change x ∈ V
    by_contra out
    apply tile_outside out (center_tile x)
    apply center_room D.toDiskMap
    rw [Metric.mem_ball,dist_zero_right,center_norm]
    have low : (latticeDist 0 x:ℝ) ≤ ((t+1:ℕ):ℝ) := Nat.cast_le.mpr hx
    linarith only [low,room,euclideanRadius_le_two_latticeDist_zero x]
  apply Set.disjoint_left.mpr
  rintro x hx (⟨y,e,_⟩|⟨y,e,_⟩)
  all_goals
    apply boundary_far (D:=D) (i:=x) (s:=D.offset (middle x y)) room _ hx
    rw [D.edge_offset e.mem]
    exact middle_tile e.adj

theorem Space.pivot (room : Space Q t) (tp : 2 ≤ t) (piv : w ∈ pivotal Q.event 0) :
    physicalArms 0 t w := by
  obtain ⟨ν,κ,⟨x,hx,y,hy,path⟩,miss,v,k⟩ := flip_witnesses piv
  apply physical_pivot tp room.room room.off
  · refine ⟨x,hx,y,hy,path.mono ?_⟩
    rintro z ⟨good,h⟩
    refine ⟨?_,h⟩
    by_cases ne : z = 0
    · simp [openSites,ne]
    change Function.update w 0 true z = true
    rw [Function.update_of_ne ne,← v z ne];exact good
  rintro ⟨i,hi,j,hj,p⟩
  apply miss
  refine ⟨i,hi,j,hj,p.mono ?_⟩
  rintro z ⟨good,h⟩
  refine ⟨?_,h⟩
  by_cases ne : z = 0
  · simp [openSites,ne] at good
  change κ z = true
  rw [k z ne,← Function.update_of_ne ne false w]
  exact good

theorem carry_move (H : Move 0 r s u v) (st : s ≤ t) (room : Space Q t) :
    u ∈ Q.event ↔ v ∈ Q.event := by
  have fit (w : Config) (z : Site) (hz : z ∈ boxAround 0 s) :
      z ∈ openSites w ∩ Q.sites ↔ w z = true :=
    ⟨fun h => h.1,fun h => ⟨h,room.room (Nat.le_trans hz (by omega))⟩⟩
  have away (x : Site) (hx : x ∈ Q.source ∪ Q.target) : s ≤ latticeDist 0 x :=
    le_of_not_gt fun h => Set.disjoint_left.mp room.off
      (show latticeDist 0 x ≤ t+1 by omega) hx
  have ext' (z : Site) (hz : z∉boxAround 0 r) :
      z ∈ openSites u ∩ Q.sites ↔ z ∈ openSites v ∩ Q.sites := by
    simp only [openSites,mem_inter_iff,mem_ofPred_eq,H.same hz]
  constructor
  · rintro ⟨x,hx,y,hy,p⟩
    exact ⟨x,hx,y,hy,(H.walk ext' (fit u) (fit v) (away x (.inl hx)) (away y (.inr hy))).mp p⟩
  rintro ⟨x,hx,y,hy,p⟩
  exact ⟨x,hx,y,hy,(H.walk ext' (fit u) (fit v) (away x (.inl hx)) (away y (.inr hy))).mpr p⟩

theorem carry (H : Change 0 r s u v) (st : s ≤ t) (room : Space Q t) :
    u ∈ Q.event ↔ v ∈ Q.event :=
  carry_move H.move st room

private theorem flip_other {ι : Type} {x y : ι} (h : x ≠ y) (a : ι → Bool) :
    flipAt y a x = a x := by
  classical
  exact Function.update_of_ne h _ _

theorem flip_change (H : Change 0 r s u v) : Change 0 r s (flipAt 0 u) (flipAt 0 v) := by
  have same (w : Config) (z : Site) (ne : z ≠ 0) : flipAt 0 w z = w z :=
    flip_other ne w
  have ok (w : Config) (good : safe (shiftConfig 0 w) r s) :
      safe (shiftConfig 0 (flipAt 0 w)) r s := by
    have read : EqOn (shiftConfig 0 (flipAt 0 w)) (shiftConfig 0 w) (GPSLocal.band 0 r s) := by
      intro z hz
      have ne : z ≠ 0 := by rintro rfl; exact hz.2 (by simp [boxAround,latticeDist_self])
      simpa only [shiftConfig,zero_add] using same w z ne
    have no : shiftConfig 0 w ∉ Bridge.failure r s := fun h => h.elim good.1 good.2
    have off : shiftConfig 0 (flipAt 0 w) ∉ Bridge.failure r s :=
      fun h => no ((Bridge.failure_reads r s read).mp h)
    exact ⟨fun h => off (.inl h),fun h => off (.inr h)⟩
  refine ⟨H.wide,?_,by simp [flipAt,H.hub],
    (physical_congr (fun {_} hz => same u _ hz.2)).mpr H.left,
    (physical_congr (fun {_} hz => same v _ hz.2)).mpr H.right,ok u H.free,ok v H.clear⟩
  intro z hz
  have ne : z ≠ 0 := by rintro rfl; exact hz (by simp [boxAround,latticeDist_self])
  rw [same u z ne,same v z ne,H.same hz]

theorem carry_pivot (H : Change 0 r s u v) (st : s ≤ t) (room : Space Q t)
    (piv : u ∈ pivotal Q.event 0) : v ∈ pivotal Q.event 0 :=
  fun h => piv ((carry H st room).trans (h.trans (carry (flip_change H) st room).symm))

#print axioms Space.pivot
#print axioms carry_pivot
end KiwiLean.R404.Triangular.PivotalAngle.Amplitude
