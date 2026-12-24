import KiwiLean.R404.CutoffBypass
import KiwiLean.R404.CutoffResponse

/-! # Simultaneous disjoint detours -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff
open Set MeasureTheory Filter GPSMarks GPSLocal ArmMenger
open scoped ENNReal Topology Classical

def clear (B : Finset Site) (r : ℕ) := {z | ∀ i ∈ B, z ∉ boxAround i r}

def painted (B : Finset Site) (r : ℕ) (u : Config) : Config :=
  fun z => if z ∈ clear B r then u z else false

theorem clear_open (B : Finset Site) (r : ℕ) (u : Config) (z : Site) :
    z ∈ openSites (painted B r u) ↔ z ∈ openSites u ∧ z ∈ clear B r := by
  by_cases h : z ∈ clear B r <;> simp [openSites,painted,h]

theorem painted_le_deleted (B : Finset Site) (r : ℕ) (u : Config) :
    openSites (painted B r u) ⊆ openSites (deleted B u) := by
  intro z h
  obtain ⟨col,out⟩ := (clear_open ..).mp h
  have ne : z ∉ B := fun hz => out z hz (by simp [boxAround,latticeDist_self])
  change deleted B u z = true
  rw [deleted,ite_eq_right ne]
  exact col

theorem detours {B A : Finset Site} {r t : ℕ} {u : Config} {D : Set Site} {x y : Site}
    (wide : r+1 < t) (sub : A ⊆ B)
    (space : (B:Set Site).Pairwise fun i j => t+r < latticeDist i j)
    (arms : ∀ i ∈ B, physicalArms i t u)
    (safe : ∀ i ∈ B, shiftConfig i u ∉ phaseEvent 3 0 (r+1) t)
    (room : ∀ i ∈ A, boxAround i t ⊆ D)
    (away : ∀ i ∈ A, t ≤ latticeDist i x ∧ t ≤ latticeDist i y)
    (path : Walk (openSites (deleted B u) ∩ D) x y) :
    Walk ((openSites (deleted B u) ∩ D) ∩ clear A r) x y := by
  induction A using Finset.induction_on with
  | empty => simpa [clear] using path
  | @insert i A fresh ih =>
    have mi := Finset.mem_insert_self i A
    have ib := sub mi
    have inc : A ⊆ insert i A := Finset.subset_insert _ _
    have prior := ih (inc.trans sub) (fun j hj => room j (inc hj))
      (fun j hj => away j (inc hj))
    let W := (openSites (deleted B u) ∩ D) ∩ clear A r
    have localW : ∀ z ∈ boxAround i t, z ∈ W ↔ z ≠ i ∧ u z = true := by
      intro z hz
      have otherDisk (j : Site) (hj : j ∈ B) (ne : i ≠ j) : z ∉ boxAround j r := by
        intro hit
        have out := space ib hj ne
        have tri := latticeDist_triangle i z j
        rw [latticeDist_comm z j] at tri
        have a : latticeDist i z ≤ t := hz
        have b : latticeDist j z ≤ r := hit
        omega
      constructor
      · rintro ⟨⟨col,_⟩,_⟩
        change deleted B u z = true at col
        by_cases zz : z ∈ B
        · simp [deleted,zz] at col
        exact ⟨fun eq => zz (eq.symm ▸ ib),by simpa [deleted,zz] using col⟩
      rintro ⟨ne,col⟩
      have zb : z ∉ B := fun hit => otherDisk z hit ne.symm (by simp [boxAround,latticeDist_self])
      refine ⟨⟨?_,room i mi hz⟩,fun j hj => otherDisk j (sub (inc hj)) (by rintro rfl;exact fresh hj)⟩
      change deleted B u z = true
      simp [deleted,zb,col]
    have eq : (openSites (deleted B u) ∩ D) ∩ clear (insert i A) r = W \ boxAround i r := by
      ext z
      simp only [W,clear,mem_inter_iff,mem_ofPred,Finset.forall_mem_insert,Set.mem_sdiff]
      tauto
    rw [eq]
    exact (erase_disk wide (arms i ib) (safe i ib) localW (away i mi).1 (away i mi).2).mp prior

#print axioms detours
end KiwiLean.R404.Triangular.GPSPlane.Cutoff
