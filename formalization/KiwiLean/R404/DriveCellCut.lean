import KiwiLean.R404.RingRoughFreeSplit

/-! Partition the lattice into disjoint rhombi, one per integer unit
cell after rescaling. Every terminal lies on their boundaries. If an
interior site belongs to a board, the entire cell belongs to that board. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open GPSPlane.Cutoff.Moment GPSPlane.Cutoff.Moment.Seam
open GPSPlane.Cutoff.Moment.Banks GPSPlane.Cutoff.Moment.Banks.Exact RimRead

namespace Mosaic

local notation "crit" => siteLaw critical

variable {ι : Type} {n : ℕ} {D P Q : Rect} {c x y z : Site} {ω ν : Config} {b : Bool}

def base (n : ℕ) (c : Site) : Site := (c.1*n,c.2*n)
def index (n : ℕ) (x : Site) : Site := (x.1/n,x.2/n)
def tile (n : ℕ) (c : Site) : Set Site :=
  {x | c.1*n ≤ x.1 ∧ x.1 < (c.1+1)*n ∧ c.2*n ≤ x.2 ∧ x.2 < (c.2+1)*n}
def rim (n : ℕ) : Set Site :=
  {x | ∃ i : ℤ, x.1 = i*n ∨ x.2 = i*n ∨ x.1+1 = i*n ∨ x.2+1 = i*n}

theorem divide (p : 0 < n) (x : ℤ) :
    (x/n)*(n:ℤ) ≤ x ∧ x < (x/n+1)*(n:ℤ) := by
  have pn : (0:ℤ) < n := by exact_mod_cast p
  have e := Int.emod_add_mul_ediv x n
  have l := Int.emod_nonneg x pn.ne'
  have r := Int.emod_lt_of_pos x pn
  rw [add_one_mul,mul_comm (x / (n:ℤ))]
  omega

theorem covers (p : 0 < n) (x : Site) : x ∈ tile n (index n x) :=
  ⟨(divide p _).1,(divide p _).2,(divide p _).1,(divide p _).2⟩

theorem unique {x i j : ℤ} (l : i*n ≤ x) (h : x < (i+1)*n)
    (a : j*n ≤ x) (d : x < (j+1)*n) : i = j := by
  rcases lt_trichotomy i j with u|u|u
  · have := mul_gap u n
    rw [add_one_mul] at h
    omega
  · exact u
  have := mul_gap u n
  rw [add_one_mul] at d
  omega

theorem locate (mem : x ∈ tile n c) : index n x = c := by
  obtain ⟨a,b,c,d⟩ := mem
  have p : 0 < n := Nat.pos_of_ne_zero (by intro eq;simp [eq] at a b;omega)
  exact Prod.ext (unique (divide p _).1 (divide p _).2 a b)
    (unique (divide p _).1 (divide p _).2 c d)

theorem marked (sg : Exact.Segment P) (m : x ∈ (stretch P n).sites) : x ∈ rim n := by
  rcases sg with ⟨h,_⟩|⟨h,_⟩
  · exact ⟨P.xlo,Or.inl (le_antisymm (by simpa only [stretch,h] using m.2.1) m.1)⟩
  exact ⟨P.ylo,Or.inr (Or.inl (le_antisymm (by simpa only [stretch,h] using m.2.2.2)
    m.2.2.1))⟩

theorem spans {a i b x y : ℤ} (m : i*n < x) (h : x < (i+1)*n)
    (l : a*n ≤ x) (r : x ≤ b*n) (u : i*n ≤ y) (v : y < (i+1)*n) :
    a*n ≤ y ∧ y ≤ b*n := by
  have ai : a ≤ i := le_of_not_gt fun t => by have := mul_gap t n;rw [add_one_mul] at h;omega
  have ib : i < b := lt_of_not_ge fun t =>
    m.not_ge (r.trans (mul_le_mul_of_nonneg_right t (Int.natCast_nonneg n)))
  exact ⟨(mul_le_mul_of_nonneg_right ai (Int.natCast_nonneg n)).trans u,
    v.le.trans (mul_le_mul_of_nonneg_right ib (Int.natCast_nonneg n))⟩

theorem tile_subset (mem : x ∈ tile n c) (inside : x ∈ (stretch D n).sites)
    (off : x ∉ rim n) : tile n c ⊆ (stretch D n).sites := by
  intro y m
  have p := spans (lt_of_le_of_ne mem.1 fun eq => off ⟨_,Or.inl eq.symm⟩)
    mem.2.1 inside.1 inside.2.1 m.1 m.2.1
  have q := spans (lt_of_le_of_ne mem.2.2.1 fun eq => off ⟨_,Or.inr (Or.inl eq.symm)⟩)
    mem.2.2.2 inside.2.2.1 inside.2.2.2 m.2.2.1 m.2.2.2
  exact ⟨p.1,p.2,q⟩

#print axioms tile_subset

end Mosaic

end
end KiwiLean.R404.Triangular.Drive
