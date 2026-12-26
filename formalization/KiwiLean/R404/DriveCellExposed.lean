import KiwiLean.R404.DriveCellProbe

/-! Actual exposed sites are precisely the recorded perimeter in
each closed rhombus. Translate the centered chart domain to its corner. -/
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

open QuadLimit Square
theorem odd_domain (n : ℕ) : Domain (square (odd n)) := by
  let c : Site := (-(n:ℤ),-(n:ℤ))
  have m : c ∈ sites n := member.mpr (by simp [c])
  have eq : square (odd n) = Recenter.shift (sites n) c := by
    ext x
    rw [Recenter.shift,mem_ofPred_eq,member]
    simp only [square,tile,mem_ofPred_eq,Prod.fst_zero,Prod.snd_zero,
      zero_mul,zero_add,one_mul,odd,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,
      c,Prod.fst_add,Prod.snd_add,abs_le]
    omega
  rw [eq]
  exact Recenter.domain (Square.domain n) m

private theorem multiple {t j : ℤ} (p : 0 ≤ t) (q : t < n) (eq : t = j*n ∨ t+1 = j*n) :
    t = 0 ∨ t+1 = n := by
  rcases le_or_gt j 0 with h|h
  · have := mul_le_mul_of_nonneg_right h (Int.natCast_nonneg n)
    rw [zero_mul] at this
    omega
  have := mul_le_mul_of_nonneg_right (show 1 ≤ j by omega) (Int.natCast_nonneg n)
  rw [one_mul] at this
  omega

theorem exposed (m : x ∈ square n) (r : x ∈ rim n) : ∃ i, Exposed (square n) x i := by
  have px := m
  simp only [square,tile,mem_ofPred_eq,Prod.fst_zero,Prod.snd_zero,
    zero_mul,zero_add,one_mul] at px
  obtain ⟨j,h⟩ := r
  have four : (x.1 = 0 ∨ x.1+1 = n) ∨ (x.2 = 0 ∨ x.2+1 = n) := by
    rcases h with a|a|a|a
    · exact .inl (multiple px.1 px.2.1 (.inl a))
    · exact .inr (multiple px.2.2.1 px.2.2.2 (.inl a))
    · exact .inl (multiple px.1 px.2.1 (.inr a))
    exact .inr (multiple px.2.2.1 px.2.2.2 (.inr a))
  rcases four with (h|h)|(h|h)
  · exact ⟨(-1,x.2),m,fun t => by simp [square,tile] at t,
      Or.inl ⟨by simp [h],rfl⟩⟩
  · exact ⟨(n,x.2),m,fun t => by simpa [square,tile] using t.2.1,
      Or.inl ⟨by change |(n:ℤ)-x.1| = 1;rw [← h];simp,rfl⟩⟩
  · exact ⟨(x.1,-1),m,fun t => by simp [square,tile] at t,
      Or.inr (Or.inl ⟨rfl,by simp [h]⟩)⟩
  exact ⟨(x.1,n),m,fun t => by simpa [square,tile] using t.2.2.2,
    Or.inr (Or.inl ⟨rfl,by change |(n:ℤ)-x.2| = 1;rw [← h];simp⟩)⟩

#print axioms odd_domain
#print axioms exposed

end Mosaic

end
end KiwiLean.R404.Triangular.Drive
