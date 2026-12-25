import KiwiLean.R404.Dec25CorridorDiskPolarCore
import KiwiLean.R404.TriangularArmTranslation

/-! # Four alternating arms in an ordinary annulus

Only colors of sites outside the square are tested. The alternating
order of the disk contacts is expressed by the missing pairing in
the deterministic disk graph. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Rim
open Set Clock GPSLocal Bridge
open Nolin.Gates
open scoped Classical
open KiwiLean.R398.Arm.Transform.Stop.Peel

structure Routes (R : ℝ) (s : ℕ) (u : Config) where
  first : Bool
  start : Fin 4 → Site
  last : Fin 4 → Site
  exit : Fin 4 → Site
  trace : Fin 4 → Set Site
  rim : ∀ i, latticeDist 0 (start i) = s+1
  path : ∀ i, Walk (trace i) (start i) (last i)
  off : Pairwise fun i j => Disjoint (trace i) (trace j)
  sub : ∀ i, trace i ⊆ inside R \ boxAround 0 s
  color : ∀ i z, z ∈ trace i → u z = parityColor first i
  edge : ∀ i, adjacent (last i) (exit i)
  far : ∀ i, R ≤ euclideanRadius (exit i)
  lastColor : ∀ i, u (exit i) = parityColor first i
  distinct : Function.Injective exit
  cyclic : ¬joined (inside R) (last 0) (last 2) (last 1) (last 3)

def radial (R : ℝ) (s : ℕ) := {u | Nonempty (Routes R s u)}

variable {R : ℝ} {w : Config} {s : ℕ}

theorem contained (near : 2*((s:ℝ)+2) < R) : boxAround 0 s ⊆ inside R := by
  intro z h
  have sm : (latticeDist 0 z : ℝ) ≤ s := Nat.cast_le.mpr h
  change euclideanRadius z < R
  linarith only [euclideanRadius_le_two_latticeDist_zero z,sm,near]

private theorem tail_path (near : 2*((s:ℝ)+2) < R) (A : Ends R w) (i : Fin 4) :
    ∃ x, latticeDist 0 x = s+1 ∧ Walk (A.cluster i \ boxAround 0 s) x (A.last i) := by
  let X := {z | s+1 < latticeDist 0 z}
  have away : A.last i ∈ X := A.remote_last (s:=s+1) (by push_cast;linarith) i
  have start : latticeDist 0 (A.start i) ≤ 1 := adjacent_latticeDist_le_one (neighbor_adjacent _)
  have link : Walk (A.cluster i) (A.start i) (A.last i) :=
    ((A.link i).restrict_of_component (V:=A.cluster i) (fun _ h => h)).mono inter_subset_right
  rcases link.symm.stay_or_first_exit away with full|⟨z,x,path,edge,reg,inX⟩
  · have : s+1 < latticeDist 0 (A.start i) := full.target_mem.2
    omega
  have low : s+1 < latticeDist 0 z := path.target_mem.2
  have high : latticeDist 0 x ≤ s+1 := le_of_not_gt inX
  have step := (latticeDist_triangle 0 x z).trans
    (Nat.add_le_add (le_refl _) (adjacent_latticeDist_le_one (adjacent_symm edge)))
  have sub : A.cluster i ∩ X ⊆ A.cluster i \ boxAround 0 s :=
    fun _ h => ⟨h.1,fun hz => (show s+1 < latticeDist 0 _ from h.2).not_ge (Nat.le_succ_of_le hz)⟩
  exact ⟨x,by omega,((path.mono sub).tail edge ⟨reg,not_le.mpr (show s < latticeDist 0 x by omega)⟩).symm⟩

theorem included (charts : DomainCharts) (near : 2*((s:ℝ)+2) < R) :
    annulus R s ⊆ radial R s := by
  rintro u ⟨v,h,hit⟩
  have rp : 1 < R := by linarith
  obtain ⟨A⟩ := disk_ends rp hit
  obtain ⟨τ,b,color,cyclic⟩ := polar charts rp A
  choose x rad path using tail_path near A
  refine ⟨⟨b,x ∘ τ,A.last ∘ τ,A.exit ∘ τ,fun i => A.cluster (τ i) \ boxAround 0 s,
    fun i => rad _,fun i => path _,?_,?_,?_,fun i => A.edge _,fun i => A.far _,?_,
    A.distinct.comp τ.injective,cyclic⟩⟩
  · exact fun _ _ ne => Set.disjoint_left.mpr fun _ l r => ne (τ.injective (A.unique rp l.1 r.1))
  · exact fun _ _ hz => ⟨(Walk.target_mem hz.1).1,hz.2⟩
  · intro i z hz
    exact (h hz.2).trans ((Walk.target_mem hz.1).2.2.trans (color i))
  intro i
  have out : A.exit (τ i) ∉ boxAround 0 s := fun hs => (A.far _).not_gt (contained near hs)
  exact (h out).trans ((A.color _).trans (color i))

#print axioms included
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Rim

namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Rim
open Set Clock
open scoped Classical
def rings (R : ℝ) (s : ℕ) (A : Finset Site) :=
  {u : Config | ∀ i ∈ A, shiftConfig i u ∈ radial R s}

end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Rim
