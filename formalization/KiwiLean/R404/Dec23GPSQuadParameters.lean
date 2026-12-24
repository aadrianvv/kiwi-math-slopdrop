import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Sets.VietorisTopology
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-! Compact-open parameters for an arbitrary *global* planar chart, not only
axis-parallel or polygonal rectangles. Numbers and chart agree exactly with
the six fields of R404.ShortcutQuad; the terminal transport is by records. -/
noncomputable section
open Set TopologicalSpace
namespace KiwiLean.R404.GPSQuad

structure Quad (X : Type*) [TopologicalSpace X] where
  chart : X ≃ₜ ℝ × ℝ
  left : ℝ
  right : ℝ
  halfWidth : ℝ
  left_lt_right : left < right
  width_pos : 0 < halfWidth

variable {X : Type*} [TopologicalSpace X]

def data (q : Quad X) : C(X,ℝ×ℝ) × C(ℝ×ℝ,X) × ℝ × ℝ × ℝ :=
  (⟨q.chart,q.chart.continuous⟩,⟨q.chart.symm,q.chart.symm.continuous⟩,q.left,q.right,q.halfWidth)
instance : TopologicalSpace (Quad X) := .induced data inferInstance
instance [SecondCountableTopology X] [LocallyCompactSpace X] : SecondCountableTopology (Quad X) :=
  secondCountableTopology_induced _ _ _
@[fun_prop] theorem continuous_data : Continuous (@data X _) := continuous_induced_dom
@[fun_prop] theorem continuous_left : Continuous (Quad.left (X:=X)) := continuous_data.snd.snd.fst
@[fun_prop] theorem continuous_right : Continuous (Quad.right (X:=X)) := continuous_data.snd.snd.snd.fst
@[fun_prop] theorem continuous_width : Continuous (Quad.halfWidth (X:=X)) := continuous_data.snd.snd.snd.snd
@[fun_prop] theorem continuous_chart [LocallyCompactSpace X] :
    Continuous (fun p : Quad X × X => p.1.chart p.2) :=
  continuous_eval.comp ((continuous_data.fst.comp continuous_fst).prodMk continuous_snd)
@[fun_prop] theorem continuous_invchart :
    Continuous (fun p : Quad X × (ℝ×ℝ) => p.1.chart.symm p.2) :=
  continuous_eval.comp ((continuous_data.snd.fst.comp continuous_fst).prodMk continuous_snd)

abbrev Horiz := Icc (0:ℝ) 1
abbrev Vert := Icc (-1:ℝ) 1
def pt (q : Quad X) (s t : ℝ) : X :=
  q.chart.symm ((1-s)*q.left + s*q.right,t*q.halfWidth)

@[fun_prop] theorem continuous_pt : Continuous (fun p : Quad X × ℝ × ℝ => pt p.1 p.2.1 p.2.2) := by
  have c : Continuous (fun p : Quad X × ℝ × ℝ => (p.1,((1-p.2.1)*p.1.left+p.2.1*p.1.right,p.2.2*p.1.halfWidth))) := by fun_prop
  exact continuous_invchart.comp c

def rectangle (q : Quad X) : Set X :=
  {z | q.left ≤ (q.chart z).1 ∧ (q.chart z).1 ≤ q.right ∧ |(q.chart z).2| ≤ q.halfWidth}
def side (q : Quad X) (b : Bool) : Set X :=
  {z | (q.chart z).1 = (if b then q.right else q.left) ∧ |(q.chart z).2| ≤ q.halfWidth}

def rectK (q : Quad X) : Compacts X :=
  (⊤ : Compacts (Horiz × Vert)).map (fun p => pt q p.1 p.2)
    (continuous_pt.comp (continuous_const.prodMk ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))))

def sideK (q : Quad X) (b : Bool) : Compacts X :=
  (⊤ : Compacts Vert).map (fun t : Vert => pt q (if b then 1 else 0) t.val) (by
    have c : Continuous (fun t : Vert => (q,((if b then 1 else 0):ℝ),t.val)) := by fun_prop
    exact continuous_pt.comp c)

@[fun_prop] theorem continuous_rectK : Continuous (@rectK X _) := by
  apply Continuous.compacts_map' continuous_const
  exact continuous_pt.comp (continuous_fst.prodMk
    ((continuous_subtype_val.comp continuous_snd.fst).prodMk (continuous_subtype_val.comp continuous_snd.snd)))

@[fun_prop] theorem continuous_sideK (b : Bool) : Continuous (fun q : Quad X => sideK q b) := by
  apply Continuous.compacts_map' continuous_const
  have c : Continuous (fun p : Quad X × Vert => (p.1,((if b then 1 else 0):ℝ),p.2.val)) := by fun_prop
  exact continuous_pt.comp c

theorem coe_rectK (q : Quad X) : (rectK q : Set X) = rectangle q := by
  ext x
  change (∃ p : Horiz × Vert, p ∈ (⊤ : Compacts (Horiz × Vert)) ∧ pt q p.1 p.2 = x) ↔ _
  constructor
  · rintro ⟨⟨⟨s,s0,s1⟩,⟨t,t0,t1⟩⟩,_,rfl⟩
    change q.left ≤ (q.chart (q.chart.symm _)).1 ∧ _ ∧ _
    simp only [pt,q.chart.apply_symm_apply,abs_le]
    have w := q.width_pos
    have H := q.left_lt_right
    constructor
    · nlinarith only [mul_nonneg s0 (sub_nonneg.mpr H.le)]
    constructor
    · nlinarith only [mul_nonneg (sub_nonneg.mpr s1) (sub_nonneg.mpr H.le)]
    · exact ⟨by nlinarith only [mul_le_mul_of_nonneg_right t0 w.le],
        by nlinarith only [mul_le_mul_of_nonneg_right t1 w.le]⟩
  · rintro ⟨hl,hr,hy⟩
    have gap := sub_pos.mpr q.left_lt_right
    let s : Horiz := ⟨((q.chart x).1-q.left)/(q.right-q.left),div_nonneg (sub_nonneg.mpr hl) gap.le,
      (div_le_one gap).mpr (sub_le_sub_right hr _)⟩
    let t : Vert := ⟨(q.chart x).2/q.halfWidth,(le_div_iff₀ q.width_pos).mpr (by simpa using (abs_le.mp hy).1),
      (div_le_one q.width_pos).mpr (abs_le.mp hy).2⟩
    refine ⟨⟨s,t⟩,Set.mem_univ _, q.chart.injective ?_⟩
    rw [pt,q.chart.apply_symm_apply]
    apply Prod.ext
    · dsimp [s]; field_simp [gap.ne']; ring
    · dsimp [t]; field_simp [q.width_pos.ne']

theorem coe_sideK (q : Quad X) (b : Bool) : (sideK q b : Set X) = side q b := by
  ext x
  change (∃ t : Vert, t ∈ (⊤ : Compacts Vert) ∧ pt q (if b then 1 else 0) t = x) ↔ _
  constructor
  · rintro ⟨⟨t,t0,t1⟩,_,rfl⟩
    have H : -(q.halfWidth) ≤ t*q.halfWidth ∧ t*q.halfWidth ≤ q.halfWidth :=
      ⟨by nlinarith only [mul_le_mul_of_nonneg_right t0 q.width_pos.le],
       by nlinarith only [mul_le_mul_of_nonneg_right t1 q.width_pos.le]⟩
    cases b <;> simpa [side,pt,abs_le] using H
  · rintro ⟨he,hy⟩
    let t : Vert := ⟨(q.chart x).2/q.halfWidth,(le_div_iff₀ q.width_pos).mpr (by simpa using (abs_le.mp hy).1),
      (div_le_one q.width_pos).mpr (abs_le.mp hy).2⟩
    refine ⟨t,Set.mem_univ _,q.chart.injective ?_⟩
    rw [pt,q.chart.apply_symm_apply]
    apply Prod.ext
    · cases b <;> simpa using he.symm
    · dsimp [t]; field_simp [q.width_pos.ne']

#print axioms continuous_rectK
#print axioms coe_rectK
#print axioms coe_sideK
end KiwiLean.R404.GPSQuad
