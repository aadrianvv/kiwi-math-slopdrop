import KiwiLean.R404.DriveBlockSplit

/-! Pairwise nonoverlap of open board interiors gives asymptotic
factorization for the two groups of votes. Their boundary sets are
allowed to coincide and the events use the very same colors there. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open GPSPlane.Cutoff.Moment GPSPlane.Cutoff.Moment.Seam
open GPSPlane.Cutoff.Moment.Banks GPSPlane.Cutoff.Moment.Banks.Exact RimRead

namespace Disclosure

local notation "crit" => siteLaw critical

variable {ι : Type} {n : ℕ} {D P Q : Rect} {c x y z : Site} {ω ν : Config} {b : Bool}

variable {A : Set Config} {W : Site → Set Config}

open KiwiLean.R404.GPSRoom

variable {B : Set Config} {U : Set Site} {F : Finset Site}

namespace Circuit
open KiwiLean.R398 (flipColors measurable_flipColors criticalLaw_map_flip)
variable {r t : ℕ} {S V : Set Site}


def Apart (D E : Rect) :=
  D.xhi ≤ E.xlo ∨ E.xhi ≤ D.xlo ∨ D.yhi ≤ E.ylo ∨ E.yhi ≤ D.ylo

theorem on_edge {E : Rect} (off : Apart D E) (n : ℕ) :
    ∃ b a, Strip b a 0 ((stretch D n).sites ∩ (stretch E n).sites) := by
  rcases off with h|h|h|h
  · refine ⟨true,D.xhi*n,?_⟩
    rintro u ⟨l,r⟩
    have eq : u.1 = D.xhi*n := le_antisymm l.2.1
      ((mul_le_mul_of_nonneg_right h (Int.natCast_nonneg n)).trans r.1)
    simp [near,coord,eq]
  · refine ⟨true,E.xhi*n,?_⟩
    rintro u ⟨l,r⟩
    have eq : u.1 = E.xhi*n := le_antisymm r.2.1
      ((mul_le_mul_of_nonneg_right h (Int.natCast_nonneg n)).trans l.1)
    simp [near,coord,eq]
  · refine ⟨false,D.yhi*n,?_⟩
    rintro u ⟨l,r⟩
    have eq : u.2 = D.yhi*n := le_antisymm l.2.2.2
      ((mul_le_mul_of_nonneg_right h (Int.natCast_nonneg n)).trans r.2.2.1)
    simp [near,coord,eq]
  refine ⟨false,E.yhi*n,?_⟩
  rintro u ⟨l,r⟩
  have eq : u.2 = E.yhi*n := le_antisymm r.2.2.2
    ((mul_le_mul_of_nonneg_right h (Int.natCast_nonneg n)).trans l.2.2.1)
  simp [near,coord,eq]

theorem groups [Fintype ι] {κ : Type} [Fintype κ] {J : ι → Query} {G : κ → Query}
    (off : ∀ i j, Apart (J i).D (G j).D) :
    Mean (fun n => |Exact.mass (Query.panel J n ∩ Query.panel G n) -
      Exact.mass (Query.panel J n)*Exact.mass (Query.panel G n)|) 0 := by
  let L := fun i : ι × κ => fun n =>
    (stretch (J i.1).D n).sites ∩ (stretch (G i.2).D n).sites
  refine split_mean J (w:=fun _ : ι × κ => fun _ => 0) (L:=L) (fun _ _ => ?_)
    (fun i n => on_edge (off i.1 i.2) n) (Query.panel_ms G) (local_panel G) ?_
  · simp
  rintro n x ⟨m,q⟩
  obtain ⟨i,u⟩ := mem_iUnion.mp m
  obtain ⟨j,v⟩ := mem_iUnion.mp q
  exact mem_iUnion.mpr ⟨(i,j),u,v⟩

#print axioms groups

end Circuit

end Disclosure

end
end KiwiLean.R404.Triangular.Drive
