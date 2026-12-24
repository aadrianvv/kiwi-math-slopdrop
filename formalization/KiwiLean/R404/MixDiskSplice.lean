import KiwiLean.R404.MixDiskClusters

/-! # Splicing a free-hole disk exit to a rooted inner square -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Bridge
open Set Filter MeasureTheory Clock GPSLocal GPSLocal.Splice GPSMarks
open KiwiLean.R398.Arm
open scoped Classical
variable {R : ℝ} {w u v : Config} {r b s t : ℕ}
open Fan

theorem square_shade (near : 2*((s:ℝ)+1) < R) (u : Config) (c : Bool) :
    patchSites s u c ⊆ shade R u c := by
  intro z h
  have sm : (latticeDist 0 z : ℝ) ≤ s := Nat.cast_le.mpr h.1
  exact ⟨by linarith only [euclideanRadius_le_two_latticeDist_zero z,sm,near],h.2⟩

namespace Ends
variable (A : Ends R v)

theorem remote_last (near : 2*((s:ℝ)+1) < R) (i : Fin 4) :
    s < latticeDist 0 (A.last i) := by
  by_contra! h
  have hi := adjacent_euclideanRadius_le (A.edge i)
  have bd : (latticeDist 0 (A.last i) : ℝ) ≤ s := Nat.cast_le.mpr h
  linarith only [euclideanRadius_le_two_latticeDist_zero (A.last i),A.far i,hi,bd,near]

theorem passage (wide : r+1 < s) (near : 2*((s:ℝ)+1) < R)
    (same : EqOn u v (boxAround 0 r)ᶜ) (i : Fin 4) :
    ∃ P : Passage u r s (A.col i), P.entry ∈ A.cluster i ∧
      Walk (shade R u (A.col i)) P.entry (A.last i) := by
  let X := {z | r+1 < latticeDist 0 z}
  have away : A.last i ∈ X := wide.trans (A.remote_last near i)
  have start : latticeDist 0 (A.start i) ≤ 1 := adjacent_latticeDist_le_one (neighbor_adjacent _)
  let W := (shade R v (A.col i)) \ boxAround 0 r
  rcases (A.link i).symm.stay_or_first_exit away with full|⟨z,x,path,edge,reg,inX⟩
  · have : r+1 < latticeDist 0 (A.start i) := full.target_mem.2
    omega
  have low : r+1 < latticeDist 0 z := path.target_mem.2
  have high : latticeDist 0 x ≤ r+1 := le_of_not_gt inX
  have step := (latticeDist_triangle 0 x z).trans
    (Nat.add_le_add (le_refl _) (adjacent_latticeDist_le_one (adjacent_symm edge)))
  have eq : latticeDist 0 x = r+1 := by omega
  have sub : shade R v (A.col i) ∩ X ⊆ W :=
    fun _ h => ⟨h.1,fun hz => (show r+1 < latticeDist 0 _ from h.2).not_ge (Nat.le_succ_of_le hz)⟩
  have back : Walk W x (A.last i) :=
    ((path.mono sub).tail edge ⟨reg,not_le.mpr (show r < latticeDist 0 x by omega)⟩).symm
  obtain ⟨y,far,arm⟩ := walk_first_hit_radius_prefix back (eq.trans_le wide.le)
    ((A.remote_last near i).not_ge)
  refine ⟨⟨x,y,eq,far,arm.mono ?_⟩,(A.link i).trans (back.symm.mono sdiff_subset),back.mono ?_⟩
  · intro p h
    exact ⟨⟨h.2,h.1.1.2.1,(same h.1.2).trans h.1.1.2.2⟩,h.1.2⟩
  intro p h
  exact ⟨h.1.1,h.1.2.1,(same h.2).trans h.1.2.2⟩

end Ends

theorem disk_splice (wide : r+1 < s) (near : 2*((s:ℝ)+1) < R)
    (same : EqOn u v (boxAround 0 r)ᶜ) (ok : safe u r s)
    (inner : physicalArms 0 s u) (outer : v ∈ alternating (diskExit R)) :
    u ∈ alternating (diskExit R) := by
  have rp : 1 < R := by linarith only [near,Nat.cast_nonneg (α:=ℝ) s]
  obtain ⟨A,loc⟩ := (at_origin ..).mp inner
  obtain ⟨F⟩ := make_fan wide A loc
  obtain ⟨V⟩ := disk_ends rp outer
  choose P base back using V.passage wide near same
  choose σ col win using fun i => channels F (P i) ok
  have inj : Function.Injective σ := by
    have meet (i : Fin 4) : (F.port (σ i)).entry ∈ V.cluster i := by
      have lead : Walk (shade R v (V.col i)) (V.start i) (P i).entry := base i
      exact lead.trans ((win i).mono ((widen le_rfl le_rfl same _).trans
        (sdiff_subset.trans (square_shade near v _))))
    intro i j eq
    have h := meet i
    rw [eq] at h
    exact V.unique rp h (meet j)
  let e := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp inj)
  have pair (i) : V.col (e.symm i) = c A i ∧
      Walk (shellSites r s u (V.col (e.symm i))) (P (e.symm i)).entry (F.port i).entry := by
    have eq : σ (e.symm i) = i := e.apply_symm_apply _
    refine ⟨(col _).trans (congrArg (c A) eq),?_⟩
    exact (congrArg (fun n => (F.port n).entry) eq) ▸ (win (e.symm i))
  apply Ends.arms (R:=R) (w:=u) _ rp
  refine ⟨A.direction,A.ordered,A.first,fun i => V.last (e.symm i),fun i => V.exit (e.symm i),
    fun _ => V.far _,?_,fun _ => V.edge _,V.distinct.comp e.symm.injective,?_⟩
  · intro i
    have ex : V.exit (e.symm i) ∉ boxAround 0 r := by
      intro hx
      have bd : (latticeDist 0 (V.exit (e.symm i)) : ℝ) ≤ s := Nat.cast_le.mpr (Nat.le_trans hx (by omega))
      linarith only [euclideanRadius_le_two_latticeDist_zero (V.exit (e.symm i)),V.far (e.symm i),bd,near]
    exact (same ex).trans ((V.color _).trans (pair i).1)
  intro i
  have root' := (F.rooted i).mono (square_shade near u _)
  have trail := ((pair i).2.symm.mono (sdiff_subset.trans (square_shade near u _))).trans
    (back (e.symm i))
  rw [(pair i).1] at trail
  exact root'.trans trail

#print axioms disk_splice
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Bridge
