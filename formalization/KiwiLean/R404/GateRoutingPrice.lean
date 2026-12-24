import KiwiLean.R404.GateRouting

/-! Payment for four routes. Paths of opposite colours use disjoint
tubes, so the two localized Harris steps can be taken in succession
after the inner arms are fixed to mesh patches. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin.Gates
open Set MeasureTheory Filter Clock KiwiLean.R398.Arm ArmMenger
open KiwiLean.R398 (flipColors)
open RectPivotal
open scoped Classical

variable {W R m h N : ℕ} {b : Bool} {u : Fin 4 → Site}

namespace Routing
variable (P : Routing W R m h N b u)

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

theorem band_value {ω : Config} (S : Seed R m h b u ω) {i : Fin 4} {z : Site} (hz : z ∈ S.A.region i)
    {s : Bool} (live : z ∈ P.band s) : ω z = !s :=
  live.elim (S.protected P hz) (S.protected P hz)

theorem band_up : IncreasingOnSites (P.band false) (seed R m h b u) := by
  rintro ω ν ⟨S⟩ up same
  refine ⟨S.transfer ?_⟩
  intro i z hz
  rw [← S.first,← (S.A.colored i z hz).2]
  by_cases live : z ∈ P.band false
  · have col : ω z = true := P.band_value S hz live
    exact (up z col).trans col.symm
  exact (same live).symm

theorem band_down : IncreasingOnSites (P.band true)
    (flipColors ⁻¹' (seed R m h b u ∩ P.trials false)) := by
  intro ω ν hω up same
  obtain ⟨⟨S⟩,white⟩ := hω
  refine ⟨⟨S.transfer ?_⟩,(P.trials_reads false ?_).mp white⟩
  · intro i z hz
    rw [← S.first,← (S.A.colored i z hz).2]
    apply congrArg Bool.not
    by_cases live : z ∈ P.band true
    · have col : (!ω z) = false := P.band_value S hz live
      have wh : ω z = true := by simpa using col
      exact (up z wh).trans wh.symm
    exact (same live).symm
  intro z hz
  exact congrArg Bool.not (same (disjoint_left.mp P.bands_disjoint hz))

theorem trials_pay (p : Icc (0:ℝ) 1) (wp : 1 ≤ W) (rw : R ≤ W) (hp : 3 ≤ h) :
    (siteLaw p).real (seed R m h b u) *
      (siteLaw p).real (P.trials false) * (siteLaw (unitInterval.symm p)).real (P.trials true) ≤
    (siteLaw p).real (cross W (4*W) (4*W)) := by
  have up := siteLaw_partial_harris p (finite_boxAround 0 R) (P.finite_band false)
    seed_reads (P.trials_reads false) P.band_up (P.trials_inc false)
  let A := seed R m h b u ∩ P.trials false
  have read : ReadsColors (boxAround 0 R ∪ P.band false) A :=
    fun {_ _} eq => and_congr (seed_reads (eq.mono subset_union_left))
      (P.trials_reads false (eq.mono subset_union_right))
  have dualRead : ReadsColors (boxAround 0 R ∪ P.band false) (flipColors ⁻¹' A) :=
    fun {_ _} eq => read (fun {_} hz => congrArg Bool.not (eq hz))
  have fin := (finite_boxAround 0 R).union (P.finite_band false)
  have down := siteLaw_partial_harris (unitInterval.symm p) fin (P.finite_band true) dualRead
    (P.trials_reads true) P.band_down (P.trials_inc true)
  have mp : MeasurePreserving flipColors (siteLaw (unitInterval.symm p)) (siteLaw p) := by
    simpa only [Pivotal.dual_dual] using Pivotal.measurePreserving_flipColors (unitInterval.symm p)
  rw [mp.measureReal_preimage (read.measurableSet fin).nullMeasurableSet] at down
  apply ((mul_le_mul_of_nonneg_right up measureReal_nonneg).trans down).trans
  let Z := cross W (4*W) (4*W)
  have inv : (siteLaw (unitInterval.symm p)).real (flipColors ⁻¹' Z) = (siteLaw p).real Z :=
    mp.measureReal_preimage ((cross_reads ..).measurableSet (finite_boxAround ..)).nullMeasurableSet
  apply le_trans _ inv.le
  refine measureReal_mono ?_
  rintro ω ⟨⟨⟨S⟩,white⟩,dark⟩
  apply S.cross_of_linked P wp rw hp
  intro s t
  cases s
  · cases t
    · exact white.1
    exact white.2
  have eq : paint true (flipColors ω) = ω := by funext z; exact Bool.not_not _
  rw [eq]
  cases t
  · exact dark.1
  exact dark.2

end Routing

theorem strip_route_price {a : ℝ} (ap : 0 < a) (N : ℕ) :
    ∃ k : ℝ, 0 < k ∧ ∀ (p : Icc (0:ℝ) 1) {W R m h : ℕ} {b : Bool} {u : Fin 4 → Site},
      1 ≤ W → R ≤ W → 3 ≤ h → StripWindow p a h → StripWindow (unitInterval.symm p) a h →
      Routing W R m h N b u → (siteLaw p).real (seed R m h b u) * k ≤
        (siteLaw p).real (cross W (4*W) (4*W)) := by
  obtain ⟨q,qp,q1,law⟩ := linked_strip ap
  let f := q^N * q^N
  have fp : 0 < f := by unfold f; positivity
  refine ⟨f*f,mul_pos fp fp,?_⟩
  intro p W R m h b u wp rw hp white dark P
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
    (both true dark) fp.le (mul_nonneg measureReal_nonneg measureReal_nonneg)).trans (P.trials_pay p wp rw hp)

theorem uniform_route_price (N : ℕ) :
    ∃ k : ℝ, 0 < k ∧ ∀ {W R m h : ℕ} {b : Bool} {u : Fin 4 → Site},
      1 ≤ W → R ≤ W → 3 ≤ h → Routing W R m h N b u →
        (siteLaw critical).real (seed R m h b u) * k ≤ (siteLaw critical).real (cross W (4*W) (4*W)) := by
  obtain ⟨a,ap,law⟩ := record_critical_strip_windows
  obtain ⟨k,kp,pay⟩ := strip_route_price ap N
  refine ⟨k,kp,?_⟩
  intro W R m h b u wp rw hp P
  have eq : unitInterval.symm critical = critical :=
    Subtype.ext (by change 1-(1:ℝ)/2 = 1/2; norm_num)
  exact pay critical wp rw hp (law h) (by rw [eq]; exact law h) P

#print axioms uniform_route_price
end KiwiLean.R404.Triangular.Nolin.Gates
