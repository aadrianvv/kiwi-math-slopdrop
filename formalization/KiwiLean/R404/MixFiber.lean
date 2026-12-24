import KiwiLean.R404.MixApprox

/-! # Exact likelihood ratios on an annular cylinder

After fixing the colours in the overlap, the inside likelihood is
independent of every extension event determined outside the inner cut. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Bridge
open Set Filter MeasureTheory Nolin Nolin.Gates Clock PivotalAngle
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Classical
open GPSLocal GPSMarks Real
variable {s r b t n m : ℕ} {S : Set Site} {E F : Set Config} {ε : ℝ}

abbrev Pattern (r m : ℕ) := GPSLocal.band 0 r m → Bool

def fiber (x : Pattern r m) := {w : Config | readColors (GPSLocal.band 0 r m) w = x}

def patch (x : Pattern r m) (w : Config) : Config :=
  fun i => if h : i ∈ GPSLocal.band 0 r m then x ⟨i,h⟩ else w i

def score (s t : ℕ) (x : Pattern r m) :=
  mass (patch x ⁻¹' frozen 0 s m) / charge s t

theorem fiber_reads (x : Pattern r m) : ReadsColors (GPSLocal.band 0 r m) (fiber x) := by
  intro w v eq
  have he : readColors (GPSLocal.band 0 r m) w = readColors _ v :=
    funext fun i => eq i.property
  exact iff_of_eq (congrArg (· = x) he)

theorem sum_mass [Fintype (GPSLocal.band 0 r m)] (em : MeasurableSet E) :
    mass E = ∑ x : Pattern r m, mass (fiber x ∩ E) := by
  have sep : Pairwise (Function.onFun Disjoint (fun x : Pattern r m => fiber x ∩ E)) :=
    fun _ _ ne => disjoint_left.mpr fun _ u v => ne (u.1.symm.trans v.1)
  have cover : (⋃ x : Pattern r m, fiber x ∩ E) = E := by
    ext w
    exact ⟨fun h => by obtain ⟨_,_,mem⟩ := mem_iUnion.mp h;exact mem,
      fun h => mem_iUnion.mpr ⟨_,rfl,h⟩⟩
  exact (congrArg mass cover.symm).trans
    (measureReal_iUnion_fintype sep (fun x => ((fiber_reads x).measurableSet (finite_band ..)).inter em))

theorem patch_reads (s : ℕ) (x : Pattern r m) :
    ReadsColors (boxAround 0 r) (patch x ⁻¹' frozen 0 s m) := by
  intro w v eq
  apply read_band s m
  intro z hz
  unfold patch
  by_cases h : z ∈ GPSLocal.band 0 r m
  · rw [dite_eq_left h,dite_eq_left h]
  rw [dite_eq_right h,dite_eq_right h]
  exact eq (by by_contra off;exact h ⟨hz.1,off⟩)

theorem fiber_fact (s t : ℕ) (x : Pattern r m) (e : Remote r E) :
    mass (fiber x ∩ (overlap s r m t ∩ E)) =
      mass (patch x ⁻¹' frozen 0 s m) * mass (fiber x ∩ (frozen 0 r t ∩ E)) := by
  have rem : Remote r (fiber x ∩ (frozen 0 r t ∩ E)) :=
    Remote.inter ⟨_,finite_band ..,fiber_reads _,fun _ hx => lt_of_not_ge hx.2⟩
      (Remote.inter ⟨_,finite_band ..,read_band ..,fun _ hx => lt_of_not_ge hx.2⟩ e)
  obtain ⟨S,fin,read,out⟩ := rem
  have dis : Disjoint (boxAround 0 r) S :=
    disjoint_left.mpr fun _ a b => (out _ b).not_ge a
  rw [← independent (finite_boxAround ..) fin dis (patch_reads s x) read]
  congr 1
  ext w
  have eq (h : w ∈ fiber x) : patch x w = w := by
    have same : readColors (GPSLocal.band 0 r m) w = x := h
    rw [← same]
    ext z
    unfold patch
    split <;> rfl
  change _ ∧ (_ ∧ _) ∧ _ ↔ patch x w ∈ frozen 0 s m ∧ _ ∧ _ ∧ _
  by_cases h : w ∈ fiber x
  · rw [eq h];tauto
  tauto

theorem sum_broad [Fintype (GPSLocal.band 0 r m)] (s t : ℕ) (e : Remote r E) :
    broad s r m t E = ∑ x : Pattern r m, score s t x * mass (fiber x ∩ (frozen 0 r t ∩ E)) := by
  have ms : MeasurableSet (overlap s r m t ∩ E) :=
    (((read_band _ _).measurableSet (finite_band ..)).inter
      ((read_band _ _).measurableSet (finite_band ..))).inter e.meas
  rw [broad,sum_mass (r:=r) (m:=m) ms,Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [fiber_fact s t x e,score,div_mul_eq_mul_div]

#print axioms sum_broad
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Bridge
