import KiwiLean.R404.TriangularRectPivotalGeometry

/-! Margulis--Russo for the actual finite axis-rectangle crossing.
No interpretation of the coloring at the rectangle boundary is
changed in the finite product. -/

namespace KiwiLean.R404.Triangular.RectPivotal

open Set Function MeasureTheory ProbabilityTheory
open KiwiLean.R404.Triangular.Pivotal
open scoped ENNReal Classical BigOperators
noncomputable section

def rectRussoEvent (w h : ℕ) : Set (axisRectangle 0 0 w h → Bool) :=
  {a | fillBits (axisRectangle 0 0 w h) a∈horizontalRect 0 0 w h}

theorem rect_reads (w h : ℕ) : ReadsSites (axisRectangle 0 0 w h) (horizontalRect 0 0 w h) :=
  fun _ _ he => KiwiLean.R398.Arm.local_horizontalRect 0 0 w h he

theorem rectRussoEvent_increasing (w h : ℕ) : IncreasingColors (rectRussoEvent w h) := by
  intro b a ha hab
  change fillBits _ b ∈ horizontalRect 0 0 w h
  obtain ⟨l,r,hl,hr,p⟩ := ha
  refine ⟨l,r,hl,hr,p.mono ?_⟩
  intro q hq
  have inside := hq.2
  have qa : a ⟨q,inside⟩=true := by
    simpa only [openSites,mem_ofPred_eq,fillBits,dite_eq_left inside] using hq.1
  refine ⟨?_,inside⟩
  change fillBits _ b q=true
  simpa only [fillBits,dite_eq_left inside] using hab _ qa

theorem rectRusso_preimage (w h : ℕ) :
    horizontalRect 0 0 w h=readColors (axisRectangle 0 0 w h) ⁻¹' rectRussoEvent w h :=
  (rect_reads w h).preimage

theorem rectProb_eq_finite (p : Set.Icc (0:ℝ) 1) (w h : ℕ) :
    (siteLaw p).real (horizontalRect 0 0 w h) =
    (colorsOnLaw (axisRectangle 0 0 w h) p).real (rectRussoEvent w h) := by
  let : Finite (axisRectangle 0 0 w h) := (axisRectangle_finite 0 0 w h).to_subtype
  rw [rectRusso_preimage,← map_measureReal_apply (measurePreserving_readColors _ p).measurable
    (Set.to_countable _).measurableSet,(measurePreserving_readColors _ p).map_eq]

theorem rect_update_mono (w h : ℕ) (x : Site) (ω : Config)
    (H : Function.update ω x false∈horizontalRect 0 0 w h) :
    Function.update ω x true∈horizontalRect 0 0 w h := by
  exact KiwiLean.R398.Arm.upper_horizontalRect 0 0 w h
    (show Function.update ω x false≤Function.update ω x true from fun z => by
      by_cases e : z=x
      · subst z
        simp
      · simp only [Function.update_of_ne e,le_refl]) H

private theorem not_iff_reverse {A B : Prop} (h : B→A) : (¬(A↔B)) ↔ A∧¬B := by
  constructor
  · intro hn
    refine ⟨?_,fun b => hn ⟨fun _ => b,h⟩⟩
    exact Classical.byContradiction (fun h' => hn ⟨fun a => (h' a).elim,h⟩)
  · rintro ⟨a,no⟩ eq
    exact no (eq.mp a)

theorem finite_pivotal_iff_rect {w h : ℕ} (i : axisRectangle 0 0 w h) (ω : Config) :
    readColors (axisRectangle 0 0 w h) ω ∈ KiwiLean.R404.pivotal (rectRussoEvent w h) i ↔
      pivotalRect w h i.val ω := by
  have read (ω' : Config) : readColors (axisRectangle 0 0 w h) ω'∈rectRussoEvent w h ↔
      ω'∈horizontalRect 0 0 w h := by
    change ω'∈readColors (axisRectangle 0 0 w h) ⁻¹' rectRussoEvent w h ↔ _
    rw [← rectRusso_preimage]
  change (¬(readColors _ ω∈rectRussoEvent w h ↔
    KiwiLean.R404.flipAt i (readColors _ ω)∈rectRussoEvent w h)) ↔ _
  have switch : KiwiLean.R404.flipAt i (readColors (axisRectangle 0 0 w h) ω) =
        readColors (axisRectangle 0 0 w h) (Function.update ω i.val (!ω i.val)) := by
    funext j
    rw [KiwiLean.R404.flipAt]
    by_cases hji : j=i
    · subst j
      simp only [Function.update_self,readColors]
    · have h' : j.val≠i.val := fun e => hji (Subtype.ext e)
      calc
        _ = readColors (axisRectangle 0 0 w h) ω j := dite_eq_right hji
        _ = _ := (Function.update_of_ne h' _ _).symm
  rw [switch,read,read]
  change (¬ (ω∈horizontalRect 0 0 w h ↔
    Function.update ω i.val (!ω i.val)∈horizontalRect 0 0 w h)) ↔ _
  have orig : Function.update ω i.val (ω i.val)=ω := Function.update_eq_self _ _
  have mono := rect_update_mono w h i.val ω
  unfold pivotalRect
  cases hbit : ω i.val
  · rw [hbit] at orig
    have P : ω∈horizontalRect 0 0 w h ↔ Function.update ω i.val false∈horizontalRect 0 0 w h := by
      rw [orig]
    simp only [P,Bool.not_false]
    exact (not_congr iff_comm).trans (not_iff_reverse mono)
  · rw [hbit] at orig
    have P : ω∈horizontalRect 0 0 w h ↔ Function.update ω i.val true∈horizontalRect 0 0 w h := by
      rw [orig]
    simp only [P,Bool.not_true]
    exact not_iff_reverse mono

theorem rectPivotalProbability_eq_finite (p : Set.Icc (0:ℝ) 1) {w h : ℕ} (i : axisRectangle 0 0 w h) :
    rectPivotalProbability p w h i.val =
      (colorsOnLaw (axisRectangle 0 0 w h) p).real (KiwiLean.R404.pivotal (rectRussoEvent w h) i) := by
  let : Finite (axisRectangle 0 0 w h) := (axisRectangle_finite 0 0 w h).to_subtype
  have eq : {ω | pivotalRect w h i.val ω} =
      readColors (axisRectangle 0 0 w h) ⁻¹' KiwiLean.R404.pivotal (rectRussoEvent w h) i :=
    Set.ext fun ω => (finite_pivotal_iff_rect i ω).symm
  rw [rectPivotalProbability,eq,
    ← map_measureReal_apply (measurePreserving_readColors _ p).measurable
      (Set.to_countable _).measurableSet,(measurePreserving_readColors _ p).map_eq]

theorem rectRusso_ordered (w h : ℕ) (u v : Set.Icc (0:ℝ) 1) (lt : (u:ℝ)<(v:ℝ)) :
    let : Fintype (axisRectangle 0 0 w h) := (axisRectangle_finite 0 0 w h).fintype
    ∃ p : Set.Icc (0:ℝ) 1, (p:ℝ)∈Ioo (u:ℝ) (v:ℝ) ∧
      (siteLaw v).real (horizontalRect 0 0 w h) - (siteLaw u).real (horizontalRect 0 0 w h) =
      ((v:ℝ)-(u:ℝ)) * ∑ i : axisRectangle 0 0 w h, rectPivotalProbability p w h i.val := by
  let : Fintype (axisRectangle 0 0 w h) := (axisRectangle_finite 0 0 w h).fintype
  obtain ⟨p,hp,e⟩ := finiteColorLaw_diff_russo _ (rectRussoEvent_increasing w h) u v lt
  refine ⟨p,hp,?_⟩
  rw [rectProb_eq_finite v w h,rectProb_eq_finite u w h]
  simp only [rectPivotalProbability_eq_finite]
  exact e

#print axioms rectRusso_ordered

end
end KiwiLean.R404.Triangular.RectPivotal

