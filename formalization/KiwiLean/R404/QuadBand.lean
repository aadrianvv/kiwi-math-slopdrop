import KiwiLean.R404.QuadPrefixMean

/-! Each chosen terminal misses less than a fixed fraction
of its side. Taking positive intersections preserves this bound. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical


namespace Banks.Exact.Prefix
open KiwiLean.R404.Triangular.QuadLimit

structure High (k : ℕ) (δ : ℝ) (i : ℤ) : Prop where
  pos : 0 < i
  cap : i ≤ k
  close : (2-δ)*k < 2*i

def band (k : ℕ) (δ : ℝ) : Set Signal :=
  {E | ∃ i j : ℤ, High k δ i ∧ High k δ j ∧ E = observe k 0 k i j}

variable {k : ℕ} {δ : ℝ} {i j : ℤ}

theorem High.both (a : High k δ i) (b : High k δ j) : High k δ (min i j) := by
  rcases min_choice i j with e|e
  · rwa [e]
  rwa [e]

theorem band_sub (kp : 0 < k) : band k δ ⊆ segments := by
  rintro _ ⟨i,j,a,b,rfl⟩
  exact admissible kp 0 ⟨_,_,_,by omega,a.pos,a.cap,b.pos,b.cap,rfl⟩

theorem band_common (F : Finset Signal) (sub : ∀ E ∈ F, E ∈ band k δ)
    (non : F.Nonempty) : common F ∈ band k δ := by
  induction F using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty non).elim
  | @insert E F _ ih =>
    have first := sub E (Finset.mem_insert_self _ _)
    by_cases ne : F.Nonempty
    · obtain ⟨i,j,a,b,e⟩ := first
      obtain ⟨x,y,c,d,f⟩ := ih (fun _ m => sub _ (Finset.mem_insert_of_mem m)) ne
      refine ⟨_,_,a.both c,b.both d,?_⟩
      rw [show common (insert E F) = fun n => E n ∩ common F n by ext;simp [common],e,f]
      have h : (k:ℤ) ≤ 3*(k:ℤ) := by omega
      simpa only [min_self] using funext (merge (b:=0) (by omega) h h i j x y)
    rw [Finset.not_nonempty_iff_eq_empty.mp ne,show common (insert E ∅) = E by ext;simp [common]]
    exact first

theorem band_slow {E : Signal} (mem : E ∈ band k δ) :
    Slow (fun n => mass (E n)) := by
  obtain ⟨i,j,a,b,rfl⟩ := mem
  have p := a.pos
  have q := a.cap
  have g : Geometry (box k 0 k) (west k 0 i) (east k 0 j) := by
    refine ⟨?_,?_,?_,Or.inl ⟨rfl,a.pos⟩,Or.inl ⟨rfl,b.pos⟩,disjoint_left.mpr ?_⟩
    · exact ⟨by dsimp [box];omega,p.trans_le q⟩
    · exact ⟨le_rfl,by dsimp [west,box];omega,le_rfl,q⟩
    · exact ⟨by dsimp [east,box];omega,le_rfl,le_rfl,b.cap⟩
    intro x u v
    simp only [west,east,Rect.sites,Set.mem_ofPred_eq] at u v
    omega
  exact g.slow true

#print axioms band_common
#print axioms band_slow

end Banks.Exact.Prefix
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
