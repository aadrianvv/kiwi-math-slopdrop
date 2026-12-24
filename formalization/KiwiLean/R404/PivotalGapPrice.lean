import KiwiLean.R404.PivotalGapArm
import KiwiLean.R398.HalfRingComplete

/-! # Independent outer price at an angular collision

The location and color of the short side depend only on the marked
domain. Its arm costs a power of its angular width in addition to
the four arms inside the central box. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle
open Set Filter Metric Real MeasureTheory KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel
open ArmMenger Pivotal
open scoped Topology Classical

variable {V A : Set Site} {D : Pointed V} {ω : Config} {col : Bool}
    {a b c d ε p : ℝ} {t : ℕ}

theorem narrow_side {z : Triple} (tag : Tagged D z) (bad : ¬Wide ε⁻¹ z) :
    z 0-0 ≤ ε ∨ z 1-z 0 ≤ ε ∨ z 2-z 1 ≤ ε ∨ 2*π-z 2 ≤ ε := by
  by_contra! h
  apply bad
  constructor
  · intro i
    fin_cases i
    · change 1 / ε⁻¹ ≤ distEnd (z 0)
      rw [one_div,inv_inv,distEnd,le_min_iff]
      constructor <;> linarith only [h.1,h.2.2.2,tag.first,tag.next]
    · change 1 / ε⁻¹ ≤ distEnd (z 1)
      rw [one_div,inv_inv,distEnd,le_min_iff]
      constructor <;> linarith only [h.1,h.2.2.2,tag.first,tag.next]
    change 1 / ε⁻¹ ≤ distEnd (z 2)
    rw [one_div,inv_inv,distEnd,le_min_iff]
    constructor <;> linarith only [h.1,h.2.2.2,tag.first,tag.next]
  all_goals
    simp only [one_div,inv_inv,distEnd,le_min_iff]
    constructor <;> linarith only [h.1,h.2.1,h.2.2.1,h.2.2.2,tag.first,tag.next,(tag.range 0).1]

theorem narrow_outer (dom : Domain V) {z : Triple} (tip : Corner (D.edge 0)) (tag : Tagged D z)
    (room : 2*(t:ℝ)+1 ≤ legRatio * radius V) (mesh : D.Mesh ε)
    (tiny : ε ≤ 1/100) (bad : ¬Wide ε⁻¹ z) :
    ∃ (L : Pointed V) (col : Bool), L.Mesh ε ∧
      pivotal (D.quad dom z).event 0 ⊆ viewColor col ⁻¹' arm (V \ boxAround 0 t) L.coord (2*ε) (√ε) := by
  rcases narrow_side tag bad with l|m|r|s
  · exact ⟨D.repoint 0,true,mesh,fun _ piv =>
      (passages dom tip tag piv).1.outer room mesh tiny l⟩
  · exact ⟨D.repoint (z 0),false,mesh,fun _ piv =>
      (passages dom tip tag piv).2.outer room mesh tiny m⟩
  · exact ⟨D.repoint (z 1),true,mesh,fun _ piv =>
      (passages dom tip tag piv).1.reverse.outer room mesh tiny r⟩
  exact ⟨D.repoint (z 2),false,mesh,fun _ piv =>
    (passages dom tip tag piv).2.reverse.outer room mesh tiny s⟩

theorem arm_reads {ρ : Site → ℝ} (col : Bool) :
    ReadsSites A (viewColor col ⁻¹' arm A ρ a b) := by
  intro ω ν he
  have eq : openSites (viewColor col ω) ∩ A = openSites (viewColor col ν) ∩ A := by
    ext x
    by_cases h : x ∈ A
    · cases col <;> simp [viewColor,openSites,KiwiLean.R398.flipColors,he x h]
    simp [h]
  simp only [mem_preimage,arm,mem_ofPred_eq,eq]

theorem arm_price {ρ : Site → ℝ} (fin : A.Finite) (col : Bool) :
    (siteLaw critical).real (viewColor col ⁻¹' arm A ρ a b) =
      (siteLaw critical).real (arm A ρ a b) := by
  cases col
  · have mp : MeasurePreserving (viewColor false) (siteLaw critical) (siteLaw critical) :=
      ⟨KiwiLean.R398.measurable_flipColors,KiwiLean.R398.criticalLaw_map_flip⟩
    have read : ReadsSites A (arm A ρ a b) := arm_reads true
    have meas : MeasurableSet (arm A ρ a b) := by
      let _ := fin.to_subtype
      rw [read.preimage]
      exact (Set.to_countable _).measurableSet.preimage
        (Measurable.of_eval fun x => measurable_pi_apply x.val)
    exact mp.measureReal_preimage meas.nullMeasurableSet
  rfl

theorem gap_penalty (dom : Domain V) {z : Triple} (tip : Corner (D.edge 0)) (tag : Tagged D z)
    (tp : 1 ≤ t) (room : 2*(t:ℝ)+1 ≤ legRatio * radius V) (mesh : D.Mesh ε)
    (ep : 0 < ε) (tiny : ε ≤ 1/10000) (bad : ¬Wide ε⁻¹ z) (pp : 0 < p) (gap : p < 1)
    (rings : ∀ L : Pointed V, Blocked V L.coord (4*ε) (√ε) p) :
    price (D.quad dom z) ≤ phaseCost critical 2 0 1 t *
      (128^(2*ringExponent p)*ε^(ringExponent p)) := by
  have small : ε ≤ 1/100 := by linarith
  obtain ⟨L,col,diam,out⟩ := narrow_outer dom tip tag room mesh small bad
  have fin := dom.1.subset (sdiff_subset (s := V) (t := boxAround 0 t))
  have near : 2*(t:ℝ)+1 ≤ radius (D.quad dom z).sites / 1024 := by
    change 2*(t:ℝ)+1 ≤ radius V / 1024
    unfold legRatio at room
    linarith only [room,D.toDiskMap.pos]
  have marked : MarkedQuad (D.quad dom z) := ⟨_,dom,D,z,tip,tag,rfl⟩
  have inner := pivot_phase marked tp near
  refine (measureReal_mono (subset_inter inner out)).trans ?_
  rw [measureReal_inter_of_reads critical ((finite_boxAround 0 t).subset inter_subset_left) fin
    (Set.disjoint_left.mpr fun _ x y => y.2 x.1) (shell_reads 2 0 1 t) (arm_reads col),
    arm_price fin col]
  apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
  apply (measureReal_mono (show arm (V \ boxAround 0 t) L.coord (2*ε) (√ε) ⊆
      arm V L.coord (2*ε) (√ε) from fun _ ⟨x,y,hx,hy,w⟩ =>
        ⟨x,y,hx,hy,w.mono (inter_subset_inter Subset.rfl sdiff_subset)⟩)).trans
  apply arm_power dom.1 _ ep small pp gap (rings L)
  intro x hx y hy adj
  apply (abs_dist_sub_le _ _ _).trans
  have cmp := projected_step (h := 16*ε) (D := L.toDiskMap)
    (by simpa only [mul_div_cancel_left₀ _ (by norm_num : (16:ℝ) ≠ 0)] using diam)
    hy hx (adjacent_symm adj)
  linarith only [cmp]

#print axioms gap_penalty
end KiwiLean.R404.Triangular.PivotalAngle
