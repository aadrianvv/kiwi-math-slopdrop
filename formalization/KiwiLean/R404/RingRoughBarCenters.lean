import KiwiLean.R404.RingRoughFreeEquivalent

/-! Use every integer site of a common refinement as a
possible center. All terminal probes have the same height and
are vertical, even for an original horizontal segment. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical


namespace Banks.Exact.Bar

def reach (m : ℕ) := 2*m+1
def rod (m : ℕ) (z : Site) : Rect := ⟨z.1,z.1,z.2-reach m,z.2+reach m⟩
def centers (P : Rect) : Finset Site :=
  (Finset.Icc P.xlo P.xhi) ×ˢ (Finset.Icc P.ylo P.yhi)

theorem member {P : Rect} {z : Site} : z ∈ centers P ↔ z ∈ P.sites := by
  simp only [centers,Finset.mem_product,Finset.mem_Icc,Rect.sites,Set.mem_ofPred_eq]
  tauto

variable {m n K : ℕ} {P D Q : Rect} {x y z : Site}

theorem cell (np : 0 < n) (hx : x ∈ (stretch P n).sites) :
    ∃ z ∈ centers P,
      z.1*n ≤ x.1 ∧ x.1 < z.1*n+n ∧ z.2*n ≤ x.2 ∧ x.2 < z.2*n+n ∧
      (z.1*n < x.1 → (z.1+1,z.2) ∈ centers P) := by
  have a : (0:ℤ) < n := by exact_mod_cast np
  have floor {l h t : ℤ} (lo : l*n ≤ t) (hi : t ≤ h*n) :
      ∃ q : ℤ, l ≤ q ∧ q ≤ h ∧ q*n ≤ t ∧ t < q*n+n ∧ (q*n < t → q+1 ≤ h) := by
    let q := t/(n:ℤ)
    have e : t%(n:ℤ)+q*n=t := by rw [mul_comm q];exact Int.emod_add_mul_ediv _ _
    have r := Int.emod_nonneg t a.ne'
    have s := Int.emod_lt_of_pos t a
    refine ⟨q,?_,?_,by omega,by omega,?_⟩
    · by_contra! h
      have g := mul_le_mul_of_nonneg_right (show q+1 ≤ l by omega) a.le
      rw [add_one_mul] at g
      omega
    · exact (mul_le_mul_iff_left₀ a).mp (by omega)
    exact fun p => (mul_lt_mul_iff_left₀ a).mp (p.trans_le hi)
  obtain ⟨i,u,v,r,s,t⟩ := floor (l:=P.xlo) (h:=P.xhi) (t:=x.1) hx.1 hx.2.1
  obtain ⟨j,o,p,f,g,_⟩ := floor (l:=P.ylo) (h:=P.yhi) (t:=x.2) hx.2.2.1 hx.2.2.2
  exact ⟨(i,j),member.mpr ⟨u,v,o,p⟩,r,s,f,g,fun h => member.mpr ⟨by dsimp;omega,t h,o,p⟩⟩

theorem on_rod {s : ℤ} (left : x.1 = s*n) (lo : z.2*n-↑(2*m*n:ℕ) ≤ x.2)
    (hi : x.2 ≤ z.2*n+n+↑(2*m*n:ℕ)) : x ∈ (stretch (rod m (s,z.2)) n).sites := by
  simp only [stretch,rod,reach,Rect.sites,Set.mem_ofPred_eq,Nat.cast_add,Nat.cast_one,
    sub_mul,add_mul,one_mul]
  rw [Nat.cast_mul (2*m)] at lo hi
  omega

#print axioms cell

end Banks.Exact.Bar
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
