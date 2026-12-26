import KiwiLean.R404.RingRoughPaintClear

/-! One nearby site in each terminal yields a long segment
in both terminals and one component of the clipped domain. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
variable {K M n : ℕ}

theorem lift_rects (R : Fin 3 → Rect) (x : Site)
    (close : ∀ i, ∃ z ∈ (R i).sites, latticeDist x z ≤ K)
    (bands : ∀ i j, Bands K M (R i) (R j)) :
    ∃ a b : ℤ, ∀ j : Fin M, ∀ i, (a,b+j.val) ∈ (R i).sites := by
  have bounds (i) : (R i).xlo ≤ x.1+K ∧ x.1-K ≤ (R i).xhi ∧
      (R i).ylo ≤ x.2+K ∧ x.2-K ≤ (R i).yhi := by
    obtain ⟨z,hz,near⟩ := close i
    simp only [Rect.sites,mem_ofPred_eq] at hz
    simp only [latticeDist,siteRadius,Prod.fst_sub,Prod.snd_sub] at near
    omega
  obtain ⟨a,_,_,ab⟩ := interval_lift (K:=K) (M:=M) x.1
    (fun i => (R i).xlo) (fun i => (R i).xhi)
    (fun i => (bounds i).1) (fun i => (bounds i).2.1) (fun i j => (bands i j).1)
  obtain ⟨b,_,_,bb⟩ := interval_lift (K:=K) (M:=M) x.2
    (fun i => (R i).ylo) (fun i => (R i).yhi)
    (fun i => (bounds i).2.2.1) (fun i => (bounds i).2.2.2) (fun i j => (bands i j).2)
  refine ⟨a,b,?_⟩
  intro j i
  change (R i).xlo ≤ a ∧ a ≤ (R i).xhi ∧ (R i).ylo ≤ b+j.val ∧ b+j.val ≤ (R i).yhi
  have := ab i;have := bb i;omega

theorem wide_common {H : Probe} {B : Banks} (p : H.P ⊆ B) (q : H.Q ⊆ B)
    (h : Meets H K n) (large : ∀ d ∈ H.D, Large M (d n))
    (wide : WideWith K M n H.D B) (orig : WideWith K M n B B) :
    Abundant (sites H.D n ∩ sites H.P n ∩ sites H.Q n) M := by
  obtain ⟨x,⟨⟨d,hd,xd⟩,s,hs,xs⟩,y,⟨_,t,ht,yt⟩,le⟩ := h
  have same : Bands K M (d n) (d n) :=
    ⟨fun _ => (large d hd x xd).1,fun _ => (large d hd x xd).2⟩
  let R : Fin 3 → Rect := ![d n,s n,t n]
  have close : ∀ i, ∃ z ∈ (R i).sites, latticeDist x z ≤ K := by
    intro i
    fin_cases i
    · exact ⟨x,xd,by simp [latticeDist,siteRadius]⟩
    · exact ⟨x,xs,by simp [latticeDist,siteRadius]⟩
    exact ⟨y,yt,le⟩
  have full : ∀ i j, Bands K M (R i) (R j) := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact same
    · exact (wide d hd s (p hs)).1
    · exact (wide d hd t (q ht)).1
    · exact (wide d hd s (p hs)).2
    · exact (orig s (p hs) s (p hs)).1
    · exact (orig s (p hs) t (q ht)).1
    · exact (wide d hd t (q ht)).2
    · exact (orig t (q ht) s (p hs)).1
    exact (orig t (q ht) t (q ht)).1
  obtain ⟨a,b,many⟩ := lift_rects R x close full
  exact long_piece a b fun j =>
    ⟨⟨⟨d,hd,many j 0⟩,s,hs,many j 1⟩,t,ht,many j 2⟩

#print axioms wide_common
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
