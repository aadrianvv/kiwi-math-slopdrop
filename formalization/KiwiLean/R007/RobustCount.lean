import KiwiLean.R007.AverageBallot
import KiwiLean.R007.SingleCoordinatePad

/-! # Exact-size injection from the buffered ballot event

A fixed number of additional height-one parts suffices. Since their
number is deterministic, the inverse needs no auxiliary mark.
-/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch
open MeasureTheory ProbabilityTheory Filter Real SideCLT
open scoped ENNReal

def robustCount (n : ℕ) : ℝ := Nat.card {u : atArea n // gapTests id u.val}

private theorem side_pos {m : ℕ} (hm : 0 < m) (u : atArea m) : 0 < u.val.d := by
  rcases u with ⟨⟨d,v⟩,h⟩
  change sizeOfArrays d v = m at h
  change 0 < d
  cases d
  · simp [sizeOfArrays,arrayMass] at h
    omega
  · omega

theorem pad_count {m n r : ℕ} (hm : 0 < m) (h : m + r = n) (hr : 2*m.sqrt ≤ r) :
    allowCount m m.sqrt ≤ robustCount n := by
  let A := {u : atArea m // allowance m.sqrt u.val}
  let B := {u : atArea n // gapTests id u.val}
  let add (u : atArea m) : DurfeeCode := ⟨u.val.d,pad (side_pos hm u) r u.val.counts⟩
  let trim (v : DurfeeCode) : DurfeeCode :=
    if hi : 0 < v.d then ⟨v.d,v.counts.1,dec ⟨0,hi⟩ r v.counts.2⟩ else v
  have inv (u : atArea m) : trim (add u) = u.val := by
    unfold trim
    rw [dite_eq_left (show 0 < (add u).d from side_pos hm u)]
    simp only [add,pad,dec_inc]
  have area (u : atArea m) : add u ∈ atArea n := by
    change sizeOfArrays _ (pad _ _ _) = _
    rw [pad_area,show sizeOfArrays u.val.d u.val.counts = m from u.property,h]
  let f (u : A) : B :=
    ⟨⟨add u.val,area u.val⟩,pad_cuts (side_pos hm u.val) r m.sqrt
      (by have := side_le_root u.val; omega) u.val.val.counts u.property⟩
  have inj : Function.Injective f := by
    intro u v e
    apply Subtype.ext
    apply Subtype.ext
    rw [← inv u.val,← inv v.val]
    exact congrArg trim (congrArg (fun z : B => z.val.val) e)
  exact (Nat.cast_le (α:=ℝ)).mpr (Nat.card_le_card_of_injective f inj)

local instance (n : ℕ) : MeasurableSpace (Nat.Partition n) := ⊤
local instance (n : ℕ) : DiscreteMeasurableSpace (Nat.Partition n) :=
  inferInstanceAs (@DiscreteMeasurableSpace (Nat.Partition n) ⊤)

theorem conditional_cuts (q : Tilt) (n : ℕ) (f : ℕ → ℕ) :
    (cond (boltzLaw q) (atArea n) {u | gapTests f u}).toReal =
      (Nat.card {u : atArea n // gapTests f u.val}:ℝ) / partCount n := by
  classical
  let s := {p : Nat.Partition n | gapTests f (encodePart p)}
  have fin : s.Finite := s.toFinite
  have cnt : Measure.count s = (Nat.card s:ℝ≥0∞) := by
    rw [Measure.count_apply_finite s fin,Nat.card_coe_set_eq,s.ncard_eq_toFinset_card fin]
  have he : Nat.card s = Nat.card {u : atArea n // gapTests f u.val} :=
    Nat.card_congr ((codesAtSize n).subtypeEquiv
      (p:=fun p => gapTests f (encodePart p)) (q:=fun u : atArea n => gapTests f u.val) (fun _ => Iff.rfl))
  rw [← partition_uniform_arrays,Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete]
  change (uniformOn (Set.univ : Set (Nat.Partition n)) s).toReal = _
  rw [uniformOn_univ,cnt,he,ENNReal.toReal_div,ENNReal.toReal_natCast,ENNReal.toReal_natCast,
    partCount,Nat.card_eq_fintype_card (α:=Nat.Partition n)]

theorem graphical_fraction {n : ℕ} (hn : Even n) :
    (graphicalProbability n).toReal = robustCount n / partCount n := by
  rw [graphical_conditional_probability (originalTilt n) hn,conditional_cuts]
  rfl

theorem conjugate_fraction (n : ℕ) :
    robustCount n / partCount n ≤ (conjugateProbability n).toReal := by
  let f := fun _ : ℕ => 0
  let A := {u : atArea n // gapTests id u.val}
  let B := {u : atArea n // gapTests f u.val}
  let g (u : A) : B := ⟨u.val,fun k hk =>
    le_trans (Nat.add_le_add_left (Nat.zero_le (id k)) _) (u.property k hk)⟩
  have inj : Function.Injective g := fun _ _ he => Subtype.ext (congrArg (fun z : B => z.val) he)
  rw [conjugate_conditional_probability (originalTilt n),conditional_cuts]
  exact div_le_div_of_nonneg_right ((Nat.cast_le (α:=ℝ)).mpr
    (Nat.card_le_card_of_injective _ inj)) (partCount_pos n).le

#print axioms pad_count
#print axioms graphical_fraction
#print axioms conjugate_fraction
end KiwiLean.R007.Switch
