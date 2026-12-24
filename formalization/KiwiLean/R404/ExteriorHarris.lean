import KiwiLean.R404.ExteriorPivot

/-! Partial Harris for the two colours of inward routes. The
exterior arms and the central spokes remain protected in each step. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin.Gates
open Set MeasureTheory Filter Clock KiwiLean.R398.Arm ArmMenger
open KiwiLean.R398 (flipColors)
open RectPivotal
open scoped Classical

variable {n R m h N : ℕ} {z : Site} {u : Bool → Bool → Site}

namespace Inward
variable (P : Inward n z R m h N u)

def band (s : Bool) : Set Site :=
  tube (P.nodes s false) h ∪ tube (P.nodes s true) h

def trials (s : Bool) : Set Config :=
  linked (P.nodes s false) h ∩ linked (P.nodes s true) h

theorem finite_band (s : Bool) : (P.band s).Finite := (finite_tube ..).union (finite_tube ..)

theorem trials_reads (s : Bool) : ReadsColors (P.band s) (P.trials s) :=
  fun {_ _} eq => and_congr (linked_reads _ _ (eq.mono subset_union_left))
    (linked_reads _ _ (eq.mono subset_union_right))

theorem trials_inc (s : Bool) : IncreasingColors (P.trials s) :=
  (linked_inc ..).inter (linked_inc ..)

theorem bands_disjoint : Disjoint (P.band false) (P.band true) := by
  exact Disjoint.union_left (Disjoint.union_right (P.disjoint ..) (P.disjoint ..))
    (Disjoint.union_right (P.disjoint ..) (P.disjoint ..))

theorem band_value {ω : Config} (A : Exterior n z R m ω)
    (near : ∀ s t, A.hit s t ∈ boxAround (u s t) h)
    {i j : Bool} {x : Site} (hx : x ∈ A.region i j)
    {s : Bool} (live : x ∈ P.band s) : i = s := by
  by_contra miss
  have inv : i = !s := by cases i <;> cases s <;> simp_all
  subst i
  have conflict (t : Bool) (hit : x ∈ tube (P.nodes s t) h) : False := by
    have low : R ≤ latticeDist z x := by
      rcases A.outer _ _ hx with eq|out
      · rw [eq,A.edge]
      exact (lt_of_not_ge (show ¬latticeDist z x ≤ R from out)).le
    have sep := A.apart s t j _ (A.road _ _).target_mem (by rw [A.edge];omega) _ hx
    have bound := P.localize s t x hit low
    have dist := latticeDist_triangle (A.hit s t) (u s t) x
    rw [latticeDist_comm (A.hit s t) (u s t)] at dist
    have d : latticeDist (u s t) (A.hit s t) ≤ h := near s t
    omega
  exact live.elim (conflict false) (conflict true)

theorem maintain {ω ν : Config} {s : Bool}
    (yes : ω ∈ anchored n z R m h u ∩ centre z h)
    (up : ∀ x, ω x = !s → ν x = !s) (same : EqOn ω ν (P.band s)ᶜ) :
    ν ∈ anchored n z R m h u ∩ centre z h := by
  obtain ⟨⟨A,near⟩,core⟩ := yes
  have strip (i : Bool) (x : Site) (hx : x ∈ innerStrip z h i)
      (col : ω x = !i) : ν x = !i := by
    by_cases eq : i = s
    · subst i
      exact up x col
    have inv : i = !s := by cases i <;> cases s <;> simp_all
    have out : x ∉ P.band s := by
      subst i
      exact fun hit => hit.elim (fun a => disjoint_left.mp (P.protect s false) a hx)
        (fun a => disjoint_left.mp (P.protect s true) a hx)
    exact (same out).symm.trans col
  refine ⟨⟨A.transfer ?_,near⟩,pair_mono core.1 ?_,
    pair_mono (ω:=exchange (shiftConfig z ω)) (ν:=exchange (shiftConfig z ν)) core.2 ?_⟩
  · intro i j x hx
    by_cases live : x ∈ P.band s
    · have eq := P.band_value A near hx live
      subst i
      exact up x (A.colour _ _ _ hx)
    exact (same live).symm.trans (A.colour _ _ _ hx)
  · intro x xx xy col
    apply strip false (z+x) _ col
    simp only [innerStrip,mem_ofPred_eq,latticeDist,siteRadius,add_sub_cancel_left,Bool.false_eq_true,
      ite_false]
    omega
  intro x xx xy col
  change (!ω (z+(x.2,x.1))) = true at col
  change (!ν (z+(x.2,x.1))) = true
  rw [Bool.not_eq_true'] at col ⊢
  apply strip true (z+(x.2,x.1)) _ col
  simp only [innerStrip,mem_ofPred_eq,latticeDist,siteRadius,add_sub_cancel_left,ite_true]
  omega

theorem band_up : IncreasingOnSites (P.band false) (anchored n z R m h u ∩ centre z h) :=
  fun {_ _} yes up same => P.maintain (s:=false) yes up same

theorem band_down : IncreasingOnSites (P.band true)
    (flipColors ⁻¹' ((anchored n z R m h u ∩ centre z h) ∩ P.trials false)) := by
  intro ω ν hω up same
  obtain ⟨yes,white⟩ := hω
  refine ⟨P.maintain (s:=true) yes ?_ (fun {_} hz => congrArg Bool.not (same hz)),
    (P.trials_reads false ?_).mp white⟩
  · intro x hx
    change (!ω x) = false at hx
    change (!ν x) = false
    simp only [Bool.not_eq_false'] at hx ⊢
    exact up x hx
  intro x hx
  exact congrArg Bool.not (same (disjoint_left.mp P.bands_disjoint hx))

theorem trials_pay (p : Icc (0:ℝ) 1) (np : 0 < n) (rp : 0 < R) (hp : 3 ≤ h)
    (board : boxAround z (35*h) ⊆ axisRectangle 0 0 n n) :
    (siteLaw p).real (anchored n z R m h u ∩ centre z h) *
      (siteLaw p).real (P.trials false) * (siteLaw (unitInterval.symm p)).real (P.trials true) ≤
    (siteLaw p).real {ω | pivotalRect n n z ω} := by
  let S := (axisRectangle 0 0 n n ∩ {x | R ≤ latticeDist z x}) ∪ boxAround z (69*h)
  let A := anchored n z R m h u ∩ centre z h
  have rd : ReadsColors S A := fun {_ _} eq =>
    and_congr (anchored_reads _ _ _ _ _ _ (eq.mono subset_union_left))
      (centre_reads _ _ (eq.mono subset_union_right))
  have small : S.Finite := ((axisRectangle_finite ..).subset inter_subset_left).union (finite_boxAround ..)
  have up := siteLaw_partial_harris p small (P.finite_band false)
    rd (P.trials_reads false) P.band_up (P.trials_inc false)
  let B := A ∩ P.trials false
  have read : ReadsColors (S ∪ P.band false) B :=
    fun {_ _} eq => and_congr (rd (eq.mono subset_union_left))
      (P.trials_reads false (eq.mono subset_union_right))
  have dualRead : ReadsColors (S ∪ P.band false) (flipColors ⁻¹' B) :=
    fun {_ _} eq => read (fun {_} hz => congrArg Bool.not (eq hz))
  have fin := small.union (P.finite_band false)
  have down := siteLaw_partial_harris (unitInterval.symm p) fin (P.finite_band true) dualRead
    (P.trials_reads true) P.band_down (P.trials_inc true)
  have mp : MeasurePreserving flipColors (siteLaw (unitInterval.symm p)) (siteLaw p) := by
    simpa only [Pivotal.dual_dual] using Pivotal.measurePreserving_flipColors (unitInterval.symm p)
  rw [mp.measureReal_preimage (read.measurableSet fin).nullMeasurableSet] at down
  apply ((mul_le_mul_of_nonneg_right up measureReal_nonneg).trans down).trans
  let Z := {ω | pivotalRect n n z ω}
  have localZ : ReadsColors (axisRectangle 0 0 n n) Z := by
    intro ω ν he
    have eq (b : Bool) : Function.update ω z b ∈ horizontalRect 0 0 n n ↔
        Function.update ν z b ∈ horizontalRect 0 0 n n := by
      apply local_reads (local_horizontalRect ..)
      intro x hx
      by_cases h : x = z
      · simp [h]
      rw [Function.update_of_ne h,Function.update_of_ne h,he hx]
    exact and_congr (eq true) (not_congr (eq false))
  have inv : (siteLaw (unitInterval.symm p)).real (flipColors ⁻¹' Z) = (siteLaw p).real Z :=
    mp.measureReal_preimage (localZ.measurableSet (axisRectangle_finite ..)).nullMeasurableSet
  apply le_trans _ inv.le
  refine measureReal_mono ?_
  rintro ω ⟨⟨yes,white⟩,dark⟩
  apply P.pivotal np rp hp board yes
  intro s t
  cases s
  · cases t
    · exact white.1
    exact white.2
  have eq : paint true (flipColors ω) = ω := by funext x; exact Bool.not_not _
  rw [eq]
  cases t
  · exact dark.1
  exact dark.2

end Inward

theorem strip_inward_price {a : ℝ} (ap : 0 < a) (N : ℕ) :
    ∃ k : ℝ, 0 < k ∧ ∀ (p : Icc (0:ℝ) 1) {n R m h : ℕ} {z : Site} {u : Bool → Bool → Site},
      0 < n → 0 < R → 3 ≤ h → boxAround z (35*h) ⊆ axisRectangle 0 0 n n →
      StripWindow p a h → StripWindow (unitInterval.symm p) a h →
      Inward n z R m h N u → (siteLaw p).real (anchored n z R m h u ∩ centre z h) * k ≤
        (siteLaw p).real {ω | pivotalRect n n z ω} := by
  obtain ⟨q,qp,q1,law⟩ := linked_strip ap
  let f := q^N * q^N
  have fp : 0 < f := by unfold f; positivity
  refine ⟨f*f,mul_pos fp fp,?_⟩
  intro p n R m h z u np rp hp board white dark P
  have one {v : Icc (0:ℝ) 1} (s t : Bool) (win : StripWindow v a h) :
      q^N ≤ (siteLaw v).real (linked (P.nodes s t) h) :=
    (pow_le_pow_of_le_one qp.le q1 (P.length s t)).trans (law v h hp win _)
  have both {v : Icc (0:ℝ) 1} (s : Bool) (win : StripWindow v a h) :
      f ≤ (siteLaw v).real (P.trials s) :=
    (mul_le_mul (one s false win) (one s true win) (by positivity) measureReal_nonneg).trans
      (siteLaw_finite_harris v (finite_tube ..) (finite_tube ..)
        (linked_reads ..) (linked_reads ..) (linked_inc ..) (linked_inc ..))
  rw [← mul_assoc]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (both false white) measureReal_nonneg)
    (both true dark) fp.le (mul_nonneg measureReal_nonneg measureReal_nonneg)).trans
      (P.trials_pay p np rp hp board)

#print axioms strip_inward_price
end KiwiLean.R404.Triangular.Nolin.Gates
