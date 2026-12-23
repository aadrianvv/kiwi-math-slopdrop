import KiwiLean.R404.Dec23RecordAxisLaws

/-! Physical crossing interfaces for the positive-record construction. -/
namespace KiwiLean.R404.Triangular
open Set Finset MeasureTheory Real RectPivotal
open scoped ENNReal Classical Topology BigOperators
noncomputable section

theorem core_rect_shieldBridge_subset (l : ℕ) (i : ShieldOpenIndex) (hi : i.1≠0) :
    horizontalRect (8*i.2*(l:ℤ)) (-((l/4:ℕ):ℤ)) (8*l) (2*(l/4)) ⊆ (literalShieldBridgeTest l i).event := by
  have hc := RecordCross.open_bridge_coverage l i hi
  rwa [RecordCross.Box.open_axis] at hc

theorem core_rect_rootBridge_subset (l : ℕ) :
    horizontalRect 0 (-((l/4:ℕ):ℤ)) (8*l) (2*(l/4)) ⊆ (literalRootBridgeTest l).event := by
  have hc := RecordCross.root_bridge_coverage l
  rw [RecordCross.Box.open_axis] at hc
  simpa only [RecordCross.bridgeBox,ite_true,zero_mul] using hc

theorem StripWindow.literal_bridges {p : Set.Icc (0:ℝ) 1} {q : ℝ} {m l J : ℕ}
    (H : StripWindow p q m) (hm : 1≤m) (hl : 20≤l) (hJ : 100≤J) (room : 22*l≤J*m) :
    (∀ i : ShieldOpenIndex, i.1≠0 → q^(2*J+1)≤(siteLaw p).real (literalShieldBridgeTest l i).event) ∧
      q^(2*J+1)≤(siteLaw p).real (literalRootBridgeTest l).event := by
  obtain ⟨rt,op⟩ := RecordCross.literal_bridges_strip_lower H hm (l:=l) (by omega)
    (J:=J) (by omega) ((by omega : 8*l ≤ 22*l).trans room)
  exact ⟨op,rt⟩

#print axioms core_rect_shieldBridge_subset
#print axioms core_rect_rootBridge_subset
#print axioms StripWindow.literal_bridges
end
end KiwiLean.R404.Triangular
