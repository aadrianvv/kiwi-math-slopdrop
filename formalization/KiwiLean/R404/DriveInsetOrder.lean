import KiwiLean.R404.DriveInsetGrid
import KiwiLean.R404.DriveInsetPaths

/-! Finite support of the boundary information that can affect a
panel. White connectivity suffices, with the comparison reversed
on every closed path request. -/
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

namespace Inset
open White

variable {m w : ℕ}

def cells (F : ι → Query) := marks F ×ˢ marks F

theorem finite_cells [Fintype ι] (F : ι → Query) : (cells F).Finite :=
  (marks_finite F).prod (marks_finite F)

theorem index_bound {a b x j : ℤ} (np : 0 < n)
    (l : a*n ≤ x) (h : x ≤ b*n) (u : j*n ≤ x) (v : x < (j+1)*n) :
    j ∈ Icc a b :=
  ⟨le_of_not_gt fun t => v.not_ge ((mul_le_mul_of_nonneg_right t
    (Int.natCast_nonneg n)).trans l),le_of_not_gt fun t => by have := mul_gap t n;omega⟩

theorem address (g : Gap n m w) (F : ι → Query) (i : ι) (mp : 0 < m)
    (sub : hole n m w c ⊆ (stretch (F i).D n).sites) : c ∈ cells F := by
  have a : corner n w c ∈ hole n m w c := by
    simp [hole,square,tile,mp]
  have low := included g a
  have h := sub a
  have p := Nat.zero_lt_of_lt g.fit
  exact ⟨mem_iUnion.mpr ⟨i,Or.inl (index_bound p h.1 h.2.1 low.1 low.2.1)⟩,
    mem_iUnion.mpr ⟨i,Or.inr (index_bound p h.2.2.1 h.2.2.2 low.2.2.1 low.2.2.2)⟩⟩

theorem lift_link (g : Gap n m w) (geo : Geometry D P Q)
    (same : ∀ t ∈ (stretch D n).sites, t ∈ seam n m w → ω t = ν t)
    (up : ∀ c, hole n m w c ⊆ (stretch D n).sites →
      below (trace n m w ω c b) (trace n m w ν c b)) :
    ω ∈ Exact.link D P Q b n → ν ∈ Exact.link D P Q b n := by
  rintro ⟨x,p,y,q,path⟩
  exact ⟨x,p,y,q,replace g same (fun {_ _} a h => fills g a h)
    (fun c sub => transport (up c sub))
    (fixed g (marked geo.src p)) (fixed g (marked geo.dst q)) path⟩

theorem lift_vote {k : ℕ} (g : Gap n (odd k) w) (T : Query)
    (same : ∀ t ∈ (stretch T.D n).sites, t ∈ seam n (odd k) w → ω t = ν t)
    (up : ∀ c, hole n (odd k) w c ⊆ (stretch T.D n).sites →
      below (trace n (odd k) w ω c true) (trace n (odd k) w ν c true)) :
    ω ∈ T.vote n → ν ∈ T.vote n := by
  obtain ⟨D,P,Q,b,h⟩ := T
  cases b
  · exact fun a e => a (lift_link (b:=false) g h (fun t m q => (same t m q).symm)
      (fun c sub => White.reverse (up c sub)) e)
  exact lift_link g h same up

#print axioms lift_vote

end Inset

end Mosaic

end
end KiwiLean.R404.Triangular.Drive
