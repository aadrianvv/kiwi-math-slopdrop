import KiwiLean.R404.AmplitudeLimit
import KiwiLean.R404.FillPaintLimit

/-! # The angular comparison via ordinary square switches

Each marked probe tests the same crossing twice, with a square
painted open and with it painted closed. Both tests inspect only
the original exterior bits. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle.Amplitude
open Real MeasureTheory Set Filter KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Topology
open GPSLocal GPSLocal.Splice GPSPlane.Cutoff.Moment GPSPlane.Cutoff.Moment.Fill GPSMarks
open scoped Classical
variable {Q : Quad} {t s r b : ℕ} {u w : Config}

def square (r : ℕ) (c : Bool) (w : Config) : Config :=
  fun z => if z ∈ boxAround 0 r then c else w z

def switched (r : ℕ) (Q : Quad) : Set Config :=
  {w | square r true w ∈ Q.event ∧ square r false w ∉ Q.event}

theorem square_outside (r : ℕ) (Q : Quad) : Bridge.Outside {0} r (switched r Q) := by
  refine ⟨Q.sites \ boxAround 0 r,Q.domain.1.sdiff,?_,?_⟩
  · intro u v eq
    have read (c) : square r c u ∈ Q.event ↔ square r c v ∈ Q.event := by
      apply Q.local_event
      intro z hz
      by_cases inside : z ∈ boxAround 0 r
      · simp [square,inside]
      simp only [square,ite_eq_right inside,eq ⟨hz,inside⟩]
    exact and_congr (read _) (not_congr (read _))
  intro i hi z hz
  rw [Finset.mem_singleton.mp hi]
  exact Or.inr (Nat.lt_of_not_ge hz.2)

theorem pivot_in_square (r : ℕ) (Q : Quad) : pivotal Q.event 0 ⊆ switched r Q := by
  intro w piv
  obtain ⟨ν,κ,⟨x,hx,y,hy,path⟩,miss,v,k⟩ := flip_witnesses piv
  refine ⟨⟨x,hx,y,hy,path.mono ?_⟩,?_⟩
  · rintro z ⟨good,h⟩
    refine ⟨?_,h⟩
    by_cases close : z ∈ boxAround 0 r
    · simp [openSites,square,close]
    have ne : z ≠ 0 := by rintro rfl;exact close (by simp [boxAround,latticeDist_self])
    change square r true w z = true
    rw [square,ite_eq_right close,← v _ ne]
    exact good
  rintro ⟨i,hi,j,hj,p⟩
  apply miss
  refine ⟨i,hi,j,hj,p.mono ?_⟩
  rintro z ⟨good,h⟩
  refine ⟨?_,h⟩
  by_cases close : z ∈ boxAround 0 r
  · simp [openSites,square,close] at good
  have ne : z ≠ 0 := by rintro rfl;exact close (by simp [boxAround,latticeDist_self])
  change κ z = true
  rw [k _ ne]
  simpa only [openSites,mem_ofPred,square,ite_eq_right close] using good

theorem square_cross (room : Space Q t) (good : Clean {0} r b s t w)
    (same : ∀ z ≠ 0, u z = w z) :
    u ∈ Q.event ↔ square r (u 0) w ∈ Q.event := by
  have hi := Finset.mem_singleton_self (0:Site)
  have arms : physicalArms 0 s u :=
    (physical_congr (fun {_} hz => same _ hz.2)).mpr (good.arms 0 hi)
  have ok := good.valid hi
  have eq : EqOn (shiftConfig 0 u) (shiftConfig 0 w) (GPSLocal.band 0 r s) := by
    intro z hz
    have ne : z ≠ 0 := by rintro rfl; exact hz.2 (by simp [boxAround,latticeDist_self])
    simpa only [shiftConfig,zero_add] using same z ne
  have no : shiftConfig 0 w ∉ Bridge.failure r s := fun h => h.elim ok.1 ok.2
  have off : shiftConfig 0 u ∉ Bridge.failure r s :=
    fun h => no ((Bridge.failure_reads r s eq).mp h)
  have safe : safe (shiftConfig 0 u) r s := ⟨fun h => off (.inl h),fun h => off (.inr h)⟩
  have H := solid_move (good.rb.trans (Nat.lt_of_succ_lt good.bs)) arms safe
  have e : solid 0 r u = square r (u 0) w := by
    funext z
    by_cases close : z ∈ boxAround 0 r
    · simp [solid,square,close]
    have ne : z ≠ 0 := by rintro rfl;exact close (by simp [boxAround,latticeDist_self])
    simp [solid,square,close,same z ne]
  rw [e] at H
  exact carry_move H good.st.le room

private theorem flip_other {ι : Type} {x y : ι} (h : x ≠ y) (a : ι → Bool) :
    flipAt y a x = a x := by
  classical
  exact Function.update_of_ne h _ _

theorem square_rep : Representative switched := by
  refine ⟨square_outside,pivot_in_square,?_⟩
  intro Q t r b s w room _ good sw h
  have eq := (square_cross room good (u:=w) (fun _ _ => rfl)).symm.trans
    (h.trans (square_cross room good (u:=flipAt 0 w) (fun _ ne => flip_other ne _)))
  rw [show flipAt 0 w 0 = !w 0 by simp [flipAt]] at eq
  cases e : w 0 <;> rw [e] at eq
  · exact sw.2 (eq.mpr sw.1)
  exact sw.2 (eq.mp sw.1)

#print axioms square_rep
end KiwiLean.R404.Triangular.PivotalAngle.Amplitude
