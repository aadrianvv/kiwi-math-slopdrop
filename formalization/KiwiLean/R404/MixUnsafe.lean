import KiwiLean.R404.MixPositive

/-! # The failure of annular extension with an already free inner square -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Bridge
open Set Filter MeasureTheory Nolin Nolin.Gates Clock PivotalAngle
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Classical
open GPSLocal GPSMarks Real
variable {s r b t n m : ℕ} {S : Set Site} {E F : Set Config} {ε : ℝ}
open GPSLocal.Splice ArmMenger KiwiLean.R398

def failure (r b : ℕ) := phaseEvent 3 0 (r+1) b ∪ flipColors ⁻¹' phaseEvent 3 0 (r+1) b
def wrong (s r b t : ℕ) := (frozen 0 s r ∩ failure r b) ∩ frozen 0 b t
def overlap (s r m t : ℕ) := frozen 0 s m ∩ frozen 0 r t

theorem failure_reads (r b : ℕ) : ReadsColors (GPSLocal.band 0 r b) (failure r b) := by
  intro u v eq
  have read := shell_reads 3 0 (r+1) b
  rw [Nat.add_sub_cancel] at read
  exact or_congr (read _ _ (fun _ hx => eq hx))
    (read (flipColors u) (flipColors v) (fun _ hx => congrArg Bool.not (eq hx)))

theorem failure_price {L : ℝ} (five : FiveOrder L) (rb : r < b) :
    mass (failure r b) ≤ 2*L*(((r:ℝ)+1)/b)^2 := by
  have ms : MeasurableSet (phaseEvent 3 0 (r+1) b) := by
    have rd : ReadsColors (GPSLocal.band 0 r b) (phaseEvent 3 0 (r+1) b) :=
      fun {_ _} he => shell_reads _ _ _ _ _ _ (fun _ hx => he hx)
    exact rd.measurableSet (finite_band ..)
  apply (measureReal_union_le ..).trans
  change _ + (siteLaw KiwiLean.R398.Arm.critical).real (flipColors ⁻¹' phaseEvent 3 0 (r+1) b) ≤ _
  rw [← map_measureReal_apply measurable_flipColors ms,criticalLaw_map_flip]
  have bd := five (r+1) b (by omega) rb
  rw [Nat.cast_add,Nat.cast_one] at bd
  exact (add_le_add bd bd).trans_eq (by ring)

theorem wrong_price (rb : r ≤ b) :
    mass (wrong s r b t) = charge s r * mass (failure r b) * charge b t := by
  have off : Disjoint (GPSLocal.band 0 s r) (GPSLocal.band 0 r b) :=
    disjoint_left.mpr fun _ h h' => h'.2 h.1
  have sep : Disjoint (boxAround 0 b) (GPSLocal.band 0 b t) :=
    disjoint_left.mpr fun _ h h' => h'.2 h
  have rd : ReadsColors (boxAround 0 b) (frozen 0 s r ∩ failure r b) :=
    fun {_ _} h => and_congr (read_band _ _ (h.mono fun _ hx => Nat.le_trans hx.1 rb))
      (failure_reads _ _ (h.mono sdiff_subset))
  rw [wrong,independent (finite_boxAround ..) (finite_band ..) sep rd (read_band ..),
    independent (finite_band ..) (finite_band ..) off (read_band ..) (failure_reads ..)]
  rfl

theorem overlap_crop (sr : s ≤ r) (mp : 1 ≤ m) (mt : m ≤ t) :
    frozen 0 s t ⊆ overlap s r m t := fun _ h =>
  ⟨crop le_rfl mp mt h,crop sr (mp.trans mt) le_rfl h⟩

theorem overlap_splice (sr : s ≤ r) (rp : 1 ≤ r)
    (rb : r+1 < b) (bm : b+1 < m) (mt : m < t) :
    overlap s r m t ⊆ frozen 0 s t ∪ (wrong s r b t ∪ wrong s b m t) := by
  rintro w ⟨inside,outside⟩
  apply or_iff_not_imp_right.mpr
  intro ok
  have safe₁ : w ∉ failure r b := fun bad =>
    ok (Or.inl ⟨⟨crop le_rfl rp (by omega) inside,bad⟩,crop (by omega) (by omega) le_rfl outside⟩)
  have safe₂ : w ∉ failure b m := fun bad =>
    ok (Or.inr ⟨⟨crop le_rfl (by omega) (by omega) inside,bad⟩,crop (by omega) (by omega) le_rfl outside⟩)
  obtain ⟨v,h,short⟩ := inside
  have eq {x : Site} (hx : x ∉ boxAround 0 r) : v x = w x := by
    by_contra ne;exact Bool.false_ne_true (h x (fun y => hx (Nat.le_trans y sr)) ne)
  have fail {i j : ℕ} (ri : r ≤ i) (free : w ∉ failure i j) : safe v i j := by
    have no : v ∉ failure i j := fun z => free ((failure_reads i j (fun {_} hx => eq
      (fun y => hx.2 (Nat.le_trans y ri)))).mp z)
    exact ⟨fun a => no (Or.inl a),fun a => no (Or.inr a)⟩
  refine ⟨v,h,(frozen_extension rb bm mt (fail le_rfl safe₁) (fail (by omega) safe₂) short).mpr ?_⟩
  exact (read_band r t (fun {_} hx => eq hx.2)).mpr outside

#print axioms wrong_price
#print axioms overlap_splice
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Bridge
