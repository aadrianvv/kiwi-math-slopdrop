import KiwiLean.R404.TriangularCanonicalShieldEvents

/-! Exact crossing types of closed record tests. No RSW hypothesis or restriction on the
scale, the center index, or the Bernoulli parameter is used in the identification. -/
namespace KiwiLean.R404.Triangular.RecordCross
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
noncomputable section

/-- Axis-aligned rectangles in the actual basis of the triangular lattice. -/
structure Box where
  x : ℤ
  y : ℤ
  w : ℕ
  h : ℕ
  horizontal : Bool

def Box.sites (B : Box) : Set Site :=
  Icc B.x (B.x + (B.w : ℤ)) ×ˢ Icc B.y (B.y + (B.h : ℤ))
def Box.start (B : Box) : Set Site :=
  if B.horizontal then {z | z.1 = B.x} else {z | z.2 = B.y}
def Box.finish (B : Box) : Set Site :=
  if B.horizontal then {z | z.1 = B.x + (B.w : ℤ)} else {z | z.2 = B.y + (B.h : ℤ)}
def Box.cross (B : Box) (col : Bool) : Set Config :=
  {ω | ∃ x ∈ B.start, ∃ y ∈ B.finish, Walk ({z | ω z=col} ∩ B.sites) x y}

theorem Box.finite_sites (B : Box) : B.sites.Finite :=
  (finite_Icc _ _).prod (finite_Icc _ _)

theorem Box.reads (B : Box) (col : Bool) : EventReads B.finite_sites.toFinset (B.cross col) := by
  intro ω ν he
  apply propext
  have he : Set.EqOn ω ν B.sites := by simpa only [Set.Finite.coe_toFinset] using he
  have E : {z | ω z=col} ∩ B.sites = {z | ν z=col} ∩ B.sites := by
    ext z
    constructor
    · rintro ⟨hc,hs⟩; exact ⟨(he hs).symm.trans hc,hs⟩
    · rintro ⟨hc,hs⟩; exact ⟨(he hs).trans hc,hs⟩
  change (∃ x ∈ B.start, ∃ y ∈ B.finish, Walk ({z | ω z=col} ∩ B.sites) x y) ↔
      ∃ x ∈ B.start, ∃ y ∈ B.finish, Walk ({z | ν z=col} ∩ B.sites) x y
  rw [E]

theorem Box.measurableCross (B : Box) (col : Bool) : MeasurableSet (B.cross col) :=
  (B.reads col).measurableSet

/-- Uniform in the translation c: the two horizontal lengths are 4l, the internal
vertical stitches have length 2l and the end caps have length 12l. -/
def shieldBox (l : ℕ) (j : Fin 6) (c : ℤ) : Box :=
  if j.val < 2 then
    ⟨(c-2)*(l:ℤ), (if j=0 then (4:ℤ) else -6)*l, 4*l, 2*l, true⟩
  else if j.val < 4 then
    ⟨(c-1)*(l:ℤ), (if j=2 then (4:ℤ) else -6)*l, 2*l, 2*l, false⟩
  else ⟨(c-1)*(l:ℤ), -6*(l:ℤ), 2*l, 12*l, false⟩

private theorem sites_axes (B : Box) (z : Site) :
    z ∈ B.sites ↔ B.x ≤ z.1 ∧ z.1 ≤ B.x+(B.w:ℤ) ∧ B.y ≤ z.2 ∧ z.2 ≤ B.y+(B.h:ℤ) :=
  ⟨fun h => ⟨h.1.1,h.1.2,h.2.1,h.2.2⟩,
   fun h => ⟨⟨h.1,h.2.1⟩,⟨h.2.2.1,h.2.2.2⟩⟩⟩

private theorem coordinate_identity (k l : ℕ) (i : ShieldClosedIndex) :
    let B := shieldBox l i.1 (shieldClosedCenter k i)
    B.sites = shieldClosedWindow k l i ∧ B.start = shieldClosedStart k l i ∧
      B.finish = shieldClosedEnd k l i := by
  rcases i with ⟨j,s⟩
  fin_cases j <;> refine ⟨?_,?_,?_⟩ <;> ext z <;>
    norm_num [sites_axes, Box.start, Box.finish, shieldBox, shieldClosedStart, shieldClosedEnd,
      shieldClosedWindow, shieldClosedHalfWidth, shieldWindow, Set.mem_ofPred_eq, and_assoc, sub_mul, add_mul] <;> omega

/-- Equality of actual cylinder events, not just domination of numerical lower bounds. -/
theorem literal_closed_exact (k l : ℕ) (i : ShieldClosedIndex) :
    (literalShieldClosedTest k l i).event = (shieldBox l i.1 (shieldClosedCenter k i)).cross false := by
  let B := shieldBox l i.1 (shieldClosedCenter k i)
  obtain ⟨box,st,en⟩ := coordinate_identity k l i
  have sites : (↑(literalShieldClosedTest k l i).sites:Set Site)=shieldClosedWindow k l i :=
    Set.Finite.coe_toFinset _
  ext ω
  change (∃ x ∈ shieldClosedStart k l i, ∃ y ∈ shieldClosedEnd k l i,
    Walk ({z | ω z=false} ∩ ↑(literalShieldClosedTest k l i).sites) x y) ↔
      ∃ x ∈ B.start, ∃ y ∈ B.finish, Walk ({z | ω z=false} ∩ B.sites) x y
  rw [sites,st,en,box]

/-- Reflection switches the Bernoulli parameter, including p=0 and p=1. -/
def swap (ω : Config) : Config := fun x => !(ω x)

theorem swap_preserving (p : Icc (0:ℝ) 1) :
    MeasurePreserving swap (siteLaw p) (siteLaw (unitInterval.symm p)) := by
  refine ⟨Measurable.of_eval (fun x => (show Measurable Bool.not from Measurable.of_discrete).comp
    (measurable_pi_apply x : Measurable (fun ω : Config => ω x))),?_⟩
  change (Measure.infinitePi (fun _ : Site => bernoulliMeasure true false p)).map
    (fun ω x => !ω x) = _
  rw [Measure.infinitePi_map_pi _ (fun _ => Measurable.of_discrete)]
  change Measure.infinitePi (fun _ : Site => (bernoulliMeasure true false p).map Bool.not) =
    Measure.infinitePi (fun _ : Site => bernoulliMeasure true false (unitInterval.symm p))
  have dd : unitInterval.symm (unitInterval.symm p)=p := by
    apply Subtype.ext; change 1-(1-(p:ℝ))=p; ring
  simp only [map_bernoulliMeasure,Bool.not_true,Bool.not_false]
  simp only [bernoulliMeasure_def,dd,add_comm]

theorem Box.cross_preimage (B : Box) : swap ⁻¹' B.cross true = B.cross false := by
  ext ω
  have E : {z | swap ω z = true} = {z | ω z = false} := by ext z; simp [swap]
  change (∃ x ∈ B.start, ∃ y ∈ B.finish, Walk ({z | swap ω z=true} ∩ B.sites) x y) ↔
      ∃ x ∈ B.start, ∃ y ∈ B.finish, Walk ({z | ω z=false} ∩ B.sites) x y
  rw [E]

/-- Every closed test at parameter p has *exactly* its displayed open-rectangle
probability at 1−p, for all six types and all translations. -/
theorem literal_closed_probability (p : Icc (0:ℝ) 1) (k l : ℕ) (i : ShieldClosedIndex) :
    (siteLaw p).real (literalShieldClosedTest k l i).event =
      (siteLaw (unitInterval.symm p)).real ((shieldBox l i.1 (shieldClosedCenter k i)).cross true) := by
  rw [literal_closed_exact,← Box.cross_preimage]
  exact (swap_preserving p).measureReal_preimage (Box.measurableCross _ _).nullMeasurableSet

#print axioms literal_closed_exact
#print axioms literal_closed_probability
end
end KiwiLean.R404.Triangular.RecordCross
