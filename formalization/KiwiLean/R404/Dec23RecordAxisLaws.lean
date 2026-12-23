import KiwiLean.R404.Dec23CoreWalkGeometry
import KiwiLean.R404.Dec23StripWindowCore

/-! The canonical records use physical rectangular crossings in the triangular lattice.
An arbitrary reflected bias is allowed. Only crossing estimates of specified aspect and
specified scale, not a local record hypothesis, enter the final implication. -/
namespace KiwiLean.R404.Triangular.RecordCross
open Set MeasureTheory RectPivotal
open scoped ENNReal Classical
noncomputable section

def Box.span (B : Box) : ℕ := if B.horizontal then B.w else B.h
def Box.depth (B : Box) : ℕ := if B.horizontal then B.h else B.w

theorem Box.open_axis (B : Box) : B.cross true = if B.horizontal then
    horizontalRect B.x B.y B.w B.h else verticalRect B.x B.y B.w B.h := by
  rcases B with ⟨x,y,w,h,b⟩
  cases b <;> ext ω <;> constructor <;> rintro ⟨a,u,v,c,hw⟩ <;> exact ⟨a,v,u,c,hw⟩

theorem shield_dimensions {l : ℕ} (hl : 0<l) (j : Fin 6) (c : ℤ) :
    let B := shieldBox l j c
    0<B.depth ∧ 0<B.span ∧ B.span≤6*B.depth ∧ B.span≤12*l := by
  fin_cases j <;> norm_num [Box.span,Box.depth,shieldBox] <;> omega

theorem bridge_dimensions {l : ℕ} (hl : 4≤l) (c : ℤ) :
    let B := bridgeBox l c
    0<B.depth ∧ 0<B.span ∧ B.span≤32*B.depth ∧ B.span≤8*l := by
  dsimp [Box.span,Box.depth,bridgeBox]; omega

theorem Box.strip_lower (B : Box) {p : Icc (0:ℝ) 1} {q : ℝ} {m J : ℕ}
    (H : StripWindow p q m) (hm : 1≤m) (hs : 0<B.span) (hd : 0<B.depth)
    (aspect : B.span≤J*B.depth) (room : B.span≤J*m) :
    q^(2*J+1)≤(siteLaw p).real (B.cross true) := by
  rw [B.open_axis]
  rcases B with ⟨x,y,w,h,b⟩
  cases b
  · exact H.vertical hm x y hs hd aspect room
  · exact H.horizontal hm x y hs hd aspect room

/-- All six closed cylinders in the original law, from just the open strip bound in the
reflected law. The required shape factor is six and the maximal span is precisely 12l. -/
theorem literal_closed_strip_lower {p : Icc (0:ℝ) 1} {q : ℝ} {m J k l : ℕ}
    (H : StripWindow (unitInterval.symm p) q m) (hm : 1≤m) (hl : 0<l) (hJ : 6≤J)
    (room : 12*l≤J*m) (i : ShieldClosedIndex) :
    q^(2*J+1)≤(siteLaw p).real (literalShieldClosedTest k l i).event := by
  rw [literal_closed_probability]
  obtain ⟨hd,hs,ar,range⟩ := shield_dimensions hl i.1 (shieldClosedCenter k i)
  exact Box.strip_lower _ H hm hs hd (ar.trans (Nat.mul_le_mul_right _ hJ)) (range.trans room)

/-- Both open core crossings only need the 8l span bound and work at every l≥4. -/
theorem literal_bridges_strip_lower {p : Icc (0:ℝ) 1} {q : ℝ} {m J l : ℕ}
    (H : StripWindow p q m) (hm : 1≤m) (hl : 4≤l) (hJ : 32≤J) (room : 8*l≤J*m) :
    q^(2*J+1)≤(siteLaw p).real (literalRootBridgeTest l).event ∧
    ∀ i : ShieldOpenIndex, i.1≠0 → q^(2*J+1)≤(siteLaw p).real (literalShieldBridgeTest l i).event := by
  have bound (c : ℤ) : q^(2*J+1)≤(siteLaw p).real ((bridgeBox l c).cross true) := by
    obtain ⟨hd,hs,ar,range⟩ := bridge_dimensions hl c
    exact Box.strip_lower _ H hm hs hd (ar.trans (Nat.mul_le_mul_right _ hJ)) (range.trans room)
  exact ⟨(bound 0).trans (measureReal_mono (root_bridge_coverage l)),
    fun i hi => (bound (8*i.2)).trans (measureReal_mono (open_bridge_coverage l i hi))⟩

#print axioms literal_closed_strip_lower
#print axioms literal_bridges_strip_lower
end
end KiwiLean.R404.Triangular.RecordCross
