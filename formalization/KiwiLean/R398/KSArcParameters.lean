import KiwiLean.R398.KSHexActualPairs

/-! # Exact four-arc angular coordinates
The four open arcs are separated by the actual marked parameters.
Angular slots are invariant along a continuous boundary piece missing
the marks, and their compact closures give literal midpoint contacts. -/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex

open Set Real Cardy Boundary
open scoped Topology Classical
noncomputable section

def markAngle (z : Triple) (j : Fin 4) : ℝ := ![0,z 0,z 1,z 2] j

def arcLo (z : Triple) (i : Fin 4) : ℝ := markAngle z i
def arcHi (z : Triple) (i : Fin 4) : ℝ := ![z 0,z 1,z 2,2*π] i

def arcSlot (z : Triple) (s : ℝ) : Fin 4 :=
  if s<z 0 then 0 else if s<z 1 then 1 else if s<z 2 then 2 else 3

def arcImage {V : Set KiwiLean.R404.Triangular.Site} (D : Pointed V) (z : Triple) (i : Fin 4) : Set ℂ :=
  D.edge '' Icc (arcLo z i) (arcHi z i)

theorem arcImage_closed {V : Set KiwiLean.R404.Triangular.Site} (D : Pointed V) (z : Triple) (i : Fin 4) :
    IsClosed (arcImage D z i) :=
  (isCompact_Icc.image D.edge_cont).isClosed

theorem markAngle_range {z : Triple} (wide : SC.Wide z) (j : Fin 4) :
    markAngle z j ∈ Ico 0 (2*π) := by
  fin_cases j <;> refine ⟨?_,?_⟩ <;> norm_num [markAngle] <;>
    linarith only [wide.start,wide.next,wide.last,wide.endpt,Real.pi_pos]

theorem arc_bounds {z : Triple} (w : SC.Wide z) (i : Fin 4) :
    0≤arcLo z i ∧ arcLo z i<arcHi z i ∧ arcHi z i≤2*π ∧ arcHi z i-arcLo z i<2*π := by
  fin_cases i <;> refine ⟨?_,?_,?_,?_⟩ <;> norm_num [arcLo,arcHi,markAngle] <;>
    linarith only [w.start,w.next,w.last,w.endpt,Real.pi_pos]

theorem arcSlot_mem {z : Triple} {s : ℝ}
    (bounds : s∈Ioo 0 (2*π)) (no : ∀ i : Fin 3, s≠z i) :
    s∈Ioo (arcLo z (arcSlot z s)) (arcHi z (arcSlot z s)) := by
  unfold arcSlot
  split_ifs with a b c
  · simpa [arcLo,arcHi,markAngle] using (show 0<s ∧ s<z 0 from ⟨bounds.1,a⟩)
  · simpa [arcLo,arcHi,markAngle] using
      (show z 0<s ∧ s<z 1 from ⟨lt_of_le_of_ne (le_of_not_gt a) (Ne.symm (no 0)),b⟩)
  · simpa [arcLo,arcHi,markAngle] using
      (show z 1<s ∧ s<z 2 from ⟨lt_of_le_of_ne (le_of_not_gt b) (Ne.symm (no 1)),c⟩)
  · simpa [arcLo,arcHi,markAngle] using
      (show z 2<s ∧ s<2*π from ⟨lt_of_le_of_ne (le_of_not_gt c) (Ne.symm (no 2)),bounds.2⟩)

theorem arcSlot_const {z : Triple} {θ : ℝ → ℝ} {a b : ℝ}
    (cont : ContinuousOn θ (Icc a b)) (no : ∀ t∈Icc a b, ∀ j : Fin 3, θ t≠z j)
    {r s : ℝ} (hr : r∈Icc a b) (hs : s∈Icc a b) :
    arcSlot z (θ r)=arcSlot z (θ s) := by
  have cmp (j : Fin 3) : θ r<z j ↔ θ s<z j := by
    wlog rs : r≤s generalizing r s
    · exact (this hs hr (le_of_not_ge rs)).symm
    have sub : Icc r s ⊆ Icc a b := Icc_subset_Icc hr.1 hs.2
    have cont' := cont.mono sub
    constructor <;> intro less <;> by_contra! greater
    · obtain ⟨y,hy,eq⟩ := intermediate_value_Icc rs cont' (show z j∈Icc (θ r) (θ s) from
        ⟨less.le,greater⟩)
      exact no y (sub hy) j eq
    · obtain ⟨y,hy,eq⟩ := intermediate_value_Icc' rs cont' (show z j∈Icc (θ s) (θ r) from
        ⟨less.le,greater⟩)
      exact no y (sub hy) j eq
  unfold arcSlot
  simp only [cmp 0,cmp 1,cmp 2]

theorem edge_param_eq_or_wrap {V : Set KiwiLean.R404.Triangular.Site} (D : Pointed V)
    {s t : ℝ} (hs : s∈Icc 0 (2*π)) (ht : t∈Ico 0 (2*π)) (eq : D.edge s=D.edge t) :
    s=t ∨ (s=2*π ∧ t=0) := by
  by_cases wrap : s=2*π ∧ t=0
  · exact Or.inr wrap
  · apply Or.inl
    have wind : max s t < min s t +2*π := by
      rcases le_total s t with le|le
      · rw [max_eq_right le,min_eq_left le]
        linarith [ht.2,hs.1]
      · rw [max_eq_left le,min_eq_right le]
        by_contra! both
        exact wrap ⟨by linarith [hs.2,ht.1],by linarith [hs.2,ht.1]⟩
    exact D.edge_inj wind ⟨min_le_left _ _,le_max_left _ _⟩ ⟨min_le_right _ _,le_max_right _ _⟩ eq

theorem marked_in_arc {V : Set KiwiLean.R404.Triangular.Site} (D : Pointed V)
    {z : Triple} (w : SC.Wide z) {j i : Fin 4}
    (mem : D.edge (markAngle z j)∈arcImage D z i) : i=j ∨ i=j+3 := by
  obtain ⟨t,ht,eq⟩ := mem
  have tb : t∈Icc 0 (2*π) := ⟨(arc_bounds w i).1.trans ht.1,ht.2.trans (arc_bounds w i).2.2.1⟩
  rcases edge_param_eq_or_wrap D tb (markAngle_range w j) eq with equal|⟨wrap,zero⟩
  · rw [equal] at ht
    fin_cases i <;> fin_cases j <;> simp [arcLo,arcHi,markAngle] at ht ⊢ <;>
      linarith only [w.start,w.next,w.last,w.endpt,ht.1,ht.2]
  · rw [wrap] at ht
    have i3 : i=3 := by
      fin_cases i <;> simp [arcHi] at ht ⊢ <;> linarith [w.last,w.next,w.endpt]
    have j0 : j=0 := by
      fin_cases j <;> simp [markAngle] at zero ⊢ <;> linarith [w.start,w.next,w.last]
    exact Or.inr (by rw [i3,j0];rfl)

theorem mark_not_in_open_arc {z : Triple} (w : SC.Wide z) (i j : Fin 4) :
    markAngle z j ∉ Ioo (arcLo z i) (arcHi z i) := by
  intro hi
  fin_cases i <;> fin_cases j <;> simp [arcLo,arcHi,markAngle] at hi <;>
    linarith only [w.start,w.next,w.last,w.endpt,hi.1,hi.2]

#print axioms arcSlot_const
#print axioms marked_in_arc

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex
