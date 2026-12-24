import KiwiLean.R404.RimFanExterior
import KiwiLean.R404.GateCriticalLower

/-! Local Harris in each colour pays for the outward attachments.
The price does not depend on either cut radius. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shore
open Set MeasureTheory Filter KiwiLean.R398.Arm Pivotal Nolin.Gates Clock
open KiwiLean.R398 (flipColors measurable_flipColors criticalLaw_map_flip)
open scoped Classical

variable {R Q W m l h N : ℕ} {u : Fin 4 → Site} {ω : Config} {b : Bool}

namespace Fan
variable (P : Routing W Q l h N b u)

theorem rise : IncreasingOnSites (P.band false) (fan R Q m l h b u) := by
  rintro ω ν ⟨F⟩ up same
  refine ⟨{ F with agree := ?_ }⟩
  intro i z hz
  by_cases live : z ∈ P.band false
  · have col : F.ν z = true := P.band_value F.S (F.sub i hz) live
    exact (up z ((F.agree i hz).trans col)).trans col.symm
  exact (same live).symm.trans (F.agree i hz)

theorem fall : IncreasingOnSites (P.band true)
    (flipColors ⁻¹' (fan R Q m l h b u ∩ P.trials false)) := by
  intro ω ν hω up same
  obtain ⟨⟨F⟩,white⟩ := hω
  refine ⟨⟨{ F with agree := ?_ }⟩,(P.trials_reads false ?_).mp white⟩
  · intro i z hz
    by_cases live : z ∈ P.band true
    · have col : F.ν z = false := P.band_value F.S (F.sub i hz) live
      have wh : (!ω z) = false := (F.agree i hz).trans col
      have op : ω z = true := by simpa using wh
      change (!ν z) = _
      rw [up z op,col]; rfl
    exact (congrArg Bool.not (same live).symm).trans (F.agree i hz)
  intro z hz
  exact congrArg Bool.not (same (disjoint_left.mp P.bands_disjoint hz))

theorem payment (gap : 4*R ≤ Q) (lm : 8*l ≤ Q) (mr : 4*m ≤ R)
    (qp : 1 ≤ Q) (qw : Q ≤ W) (hp : 3 ≤ h) :
    (siteLaw critical).real (fan R Q m l h b u) *
      (siteLaw critical).real (P.trials false) * (siteLaw critical).real (P.trials true) ≤
    (siteLaw critical).real (exterior (2*W) (centre W) R m) := by
  have up := siteLaw_partial_harris critical (finite_boxAround 0 Q) (P.finite_band false)
    (fan_reads (R:=R) (m:=m)) (P.trials_reads false) (rise P) (P.trials_inc false)
  let A := fan R Q m l h b u ∩ P.trials false
  have read : ReadsColors (boxAround 0 Q ∪ P.band false) A :=
    fun {_ _} eq => and_congr (fan_reads (eq.mono subset_union_left))
      (P.trials_reads false (eq.mono subset_union_right))
  have fin := (finite_boxAround 0 Q).union (P.finite_band false)
  have down := siteLaw_partial_harris critical fin (P.finite_band true) (dark_reads read)
    (P.trials_reads true) (fall P) (P.trials_inc true)
  have mp : MeasurePreserving flipColors (siteLaw critical) (siteLaw critical) :=
    ⟨measurable_flipColors,criticalLaw_map_flip⟩
  rw [mp.measureReal_preimage (read.measurableSet fin).nullMeasurableSet] at down
  apply ((mul_le_mul_of_nonneg_right up measureReal_nonneg).trans down).trans
  let Z := exterior (2*W) (centre W) R m
  have shift : (siteLaw critical).real (shiftConfig (-(centre W)) ⁻¹' Z) ≤ (siteLaw critical).real Z := by
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    have law := measurePreserving_shiftConfig critical (-(centre W))
    have step := Measure.le_map_apply (μ:=siteLaw critical) law.measurable.aemeasurable Z
    rwa [law.map_eq] at step
  apply le_trans _ ((flip_le _).trans shift)
  refine measureReal_mono ?_
  rintro ω ⟨⟨⟨F⟩,white⟩,dark⟩
  apply F.exterior_of_linked P gap lm mr qp qw hp
  intro s t
  cases s
  · cases t
    · exact white.1
    exact white.2
  have eq : paint true (flipColors ω) = ω := flip_involutive ω
  rw [eq]
  cases t
  · exact dark.1
  exact dark.2

end Fan

theorem fan_cost (N : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {R Q W m l h : ℕ} {b : Bool} {u : Fin 4 → Site},
      4*R ≤ Q → 8*l ≤ Q → 4*m ≤ R → 1 ≤ Q → Q ≤ W → 3 ≤ h →
      Routing W Q l h N b u → (siteLaw critical).real (fan R Q m l h b u) * c ≤
        (siteLaw critical).real (exterior (2*W) (centre W) R m) := by
  obtain ⟨q,qp,q1,law⟩ := linked_critical
  let f := q^N * q^N
  have fp : 0 < f := by unfold f; positivity
  refine ⟨f*f,mul_pos fp fp,?_⟩
  intro R Q W m l h b u gap lm mr qq qw hp P
  have one (s t : Bool) : q^N ≤ (siteLaw critical).real (linked (P.nodes s t) h) :=
    (pow_le_pow_of_le_one qp.le q1 (P.length s t)).trans (law h hp _)
  have both (s : Bool) : f ≤ (siteLaw critical).real (P.trials s) :=
    (mul_le_mul (one s false) (one s true) (by positivity) measureReal_nonneg).trans
      (siteLaw_finite_harris critical (finite_tube ..) (finite_tube ..)
        (linked_reads ..) (linked_reads ..) (linked_inc ..) (linked_inc ..))
  rw [← mul_assoc]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (both false) measureReal_nonneg)
    (both true) fp.le (mul_nonneg measureReal_nonneg measureReal_nonneg)).trans
    (Fan.payment P gap lm mr qq qw hp)

theorem fan_selection (k : ℕ) (kp : 32 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Q : ℕ in atTop, ∀ {s R T m r n a : ℕ},
      Mesh R m r n → Mesh Q (Q/k) a k → 1 ≤ s → 2*s ≤ R → 4*R ≤ Q → 2*Q ≤ T →
      (siteLaw critical).real (Switch.possibleExterior s T \
        (unsafeCut R m r n ∪ unsafeCut Q (Q/k) a k)) ≤
      C * (siteLaw critical).real (exterior (2*(4*Q)) (centre (4*Q)) R m) := by
  obtain ⟨D,N,kd,route⟩ := square_routing k kp
  obtain ⟨c,cp,pay⟩ := fan_cost N
  have dp : 1 ≤ D := by omega
  refine ⟨2*(644*(D:ℝ))^4/c,by positivity,?_⟩
  filter_upwards [route,eventually_ge_atTop (3*D)] with Q make big s R T m r n a M L sp wide gap endpt
  let I := Bool × (Fin 4 → ↥(cutGrid Q (Q/D) D))
  let F := fun j : I => fan R Q m (Q/k) (Q/D) j.1 (fun i => (j.2 i).val)
  let E := exterior (2*(4*Q)) (centre (4*Q)) R m
  have each (j : I) : (siteLaw critical).real (F j) * c ≤ (siteLaw critical).real E := by
    rcases (F j).eq_empty_or_nonempty with nil|⟨η,⟨A⟩⟩
    · rw [nil,measureReal_empty,zero_mul]; exact measureReal_nonneg
    obtain ⟨P⟩ := make j.1 (fun i => (j.2 i).val) (fun i => (j.2 i).property)
      ⟨A.ν,⟨A.S⟩⟩ (4*Q) le_rfl (by omega)
    have := M.mr
    have := M.rr
    have := L.mr
    have := L.rr
    exact pay gap (by omega) (by omega) (by omega) (by omega)
      ((Nat.le_div_iff_mul_le dp).mpr big) P
  have card : Fintype.card I ≤ 2*(644*D)^4 := by
    simp only [I,Fintype.card_prod,Fintype.card_bool,Fintype.card_fun,
      Fintype.card_fin,Fintype.card_coe]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (cutGrid_card ..) _)
  have cover : Switch.possibleExterior s T \ (unsafeCut R m r n ∪ unsafeCut Q (Q/k) a k) ⊆
      ⋃ j : I, F j := by
    rintro η ⟨hit,safe⟩
    exact mem_iUnion.mpr (fan_cover M L sp wide (by omega) endpt dp (by omega)
      (fun h => safe (.inl h)) (fun h => safe (.inr h)) hit)
  apply ((measureReal_mono cover).trans (measureReal_iUnion_fintype_le F)).trans
  rw [div_mul_eq_mul_div,le_div_iff₀ cp,Finset.sum_mul]
  apply (Finset.sum_le_sum (fun j _ => each j)).trans
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card) measureReal_nonneg

#print axioms fan_selection
end KiwiLean.R404.Triangular.Shore
