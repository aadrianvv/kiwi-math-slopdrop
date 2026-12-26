import KiwiLean.R404.RingRoughBarCenters

/-! For each finite list all terminal segments are vertical
copies of a single segment. In each query the centers are
arbitrarily far apart and far from the domain boundary in
units of the common probe scale. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical


namespace Banks.Exact.Bar

def clear (D : Rect) (u : Site) (r : ℕ) :=
  D.xlo+r < u.1 ∧ u.1+r < D.xhi ∧ D.ylo+r < u.2 ∧ u.2+r < D.yhi

def suite (R m : ℕ) : Set Signal :=
  {E | ∃ D u v b, Geometry D (rod m u) (rod m v) ∧ clear D u (R*m) ∧
    clear D v (R*m) ∧ R*m < latticeDist u v ∧ E = event D (rod m u) (rod m v) b}

def AveragedAt (R m : ℕ) :=
  ∀ F : Finset Signal, (∀ E ∈ F, E ∈ suite R m) →
    ∃ v, Mean (fun n => mass (common F n)) v

def VerticalAverages (R : ℕ) := ∃ᶠ m : ℕ in atTop, AveragedAt R m

variable {R m : ℕ}

theorem suite_sub : suite R m ⊆ segments := by
  rintro _ ⟨D,u,v,b,g,_,_,_,rfl⟩
  exact ⟨_,_,_,_,g.size,g.first,g.last,g.src,g.dst,g.off,rfl⟩

theorem clear_of_inside {D P : Rect} {z : Site} {K r : ℕ}
    (inside : interiorMark P D) (sm : r < K) (mem : z ∈ centers (stretch P K)) :
    clear (stretch D K) z r := by
  have step {i j : ℤ} (h : i < j) : i*K+K ≤ j*K := by
    rw [← add_one_mul]
    exact mul_le_mul_of_nonneg_right h (Int.natCast_nonneg _)
  have old := member.mp mem
  have b := step inside.1
  have c := step inside.2.1
  have d := step inside.2.2.1
  have e := step inside.2.2.2
  simp only [stretch,clear,Rect.sites,Set.mem_ofPred_eq] at old ⊢
  omega

theorem AveragedAt.prices (pay : AveragedAt R m) : PositivePrices (suite R m) := by
  intro F sub
  obtain ⟨v,h⟩ := pay F sub
  suffices Steady (common F) from ⟨_,this.slow.limit h⟩
  clear h
  induction F using Finset.induction_on with
  | empty =>
    intro ε ep
    refine ⟨0,fun n _ t _ => ?_⟩
    simpa [common,mass,errors] using ep.le
  | @insert E F _ ih =>
    rw [Finset.forall_mem_insert] at sub
    rw [show common (insert E F) = fun n => E n ∩ common F n by ext; simp [common]]
    refine Steady.both ?_ (ih sub.2)
    obtain ⟨T,eq⟩ := Query.resolve (suite_sub sub.1)
    rw [← eq]
    apply Query.voting
    have e : common {E} = E := by ext;simp [common]
    rw [eq,← e]
    exact pay _ (by simpa using sub.1)

#print axioms AveragedAt.prices

end Banks.Exact.Bar
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
