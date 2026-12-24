import KiwiLean.R404.Dec23PhysicalStripBridge
import KiwiLean.R404.Dec23ReflectedCircuits
import KiwiLean.R404.Dec23FisherInputCore
/-! Collapse the three different geometric inputs of the terminal Fourier
argument to two genuine strip bounds (one in each color). Annulus radii,
top-bottom orientation, and the 6:1 blocking board are literal lattice data. -/
noncomputable section
open Set MeasureTheory Real
open scoped ENNReal Classical
namespace KiwiLean.R404.Triangular
open RectangleCrossing RectPivotal Pivotal

theorem narrow_closed_circuit_fits (z:Site) (t:ℕ) : closedShortcutCircuit z (t/4) ⊆ closedCircuitRSWEvent z t := by
  rintro ω ⟨C,h⟩
  refine ⟨C.val,C.property.1,fun x hx=>⟨?_,(C.boundary_subset_box hx),h x hx⟩⟩
  exact (show t/8=(t/4)/2 by omega) ▸ C.boundary_lower hx

theorem blocking_rectangle_exact (s:ℕ) :
    closedVerticalCrossing s = R398.flipColors ⁻¹' verticalRect (s:ℤ) (-(3*(s:ℤ))) s (6*s) := by
  have box:axisRectangle (s:ℤ) (-(3*(s:ℤ))) s (6*s)=attachmentRectangle s:=by
    simp only [axisRectangle,attachmentRectangle,Nat.cast_mul,Nat.cast_ofNat]
    congr 2 <;> ring
  have upper:-(3*(s:ℤ))+((6*s:ℕ):ℤ)=3*(s:ℤ):=by push_cast; ring
  ext ω
  have sites:openSites (R398.flipColors ω)={z | ω z=false}:=by ext z; simp [openSites,R398.flipColors]
  change (∃x y:Site,x.2=3*(s:ℤ) ∧ y.2= -(3*(s:ℤ)) ∧ Walk ({z|ω z=false} ∩ attachmentRectangle s) x y) ↔
    ∃x y:Site,x.2= -(3*(s:ℤ)) ∧ y.2= -(3*(s:ℤ))+((6*s:ℕ):ℤ) ∧ Walk (openSites (R398.flipColors ω) ∩ axisRectangle (s:ℤ) (-(3*(s:ℤ))) s (6*s)) x y
  rw [upper,box,sites]
  exact ⟨fun ⟨x,y,hx,hy,w⟩=>⟨y,x,hy,hx,w.symm⟩,fun ⟨x,y,hx,hy,w⟩=>⟨y,x,hy,hx,w.symm⟩⟩

theorem closed_blocker_from_strip {s m J:ℕ} (hs:0<s) {p:Icc (0:ℝ) 1} {q:ℝ}
    (black:StripWindow (unitInterval.symm p) q m) (hm:1≤m) (aspect:6≤J) (room:6*s≤J*m) :
    q^(2*J+1)≤(siteLaw p).real (closedVerticalCrossing s):=by
  rw [blocking_rectangle_exact]
  rw [(measurePreserving_flipColors p).measureReal_preimage
    ((KiwiLean.R398.Arm.local_verticalRect _ _ _ _).measurableSet (axisRectangle_finite _ _ _ _)).nullMeasurableSet]
  exact black.vertical hm _ _ (by omega) hs (Nat.mul_le_mul_right _ aspect) room

theorem fisher_from_true_strips {s t₀ m J:ℕ} {p:Icc (0:ℝ) 1} {K k q:ℝ}
    (upper:∀ L:ℕ,0<L→L≤4*s→(siteLaw p).real {ω | (L:ℝ≥0∞)≤clusterRadius ω}≤K*(L:ℝ)^(-armExponent))
    (lower:∀ L:ℕ,0<L→L≤4*s→k*(L:ℝ)^(-armExponent)≤(siteLaw p).real {ω | (L:ℝ≥0∞)≤clusterRadius ω})
    (red:StripWindow p q m) (black:StripWindow (unitInterval.symm p) q m)
    (hs:0<s) (hm:1≤m) (jbig:100≤J) (tbig:80≤t₀) (room:6*s≤J*m) :
    let a:=q^(2*J+1)
    FisherPublishedInputs s t₀ p K k (a^4) a (a^4) (a^4) a := by
  intro a
  apply FisherPublishedInputs.of_arm_shield_blocker_strip upper lower
  · intro t t₀t ts z
    have H:=black.open_circuit hm z (t:=t/4) (j:=J) (by omega) (by omega) (show 2*(t/4)≤J*m from (by omega : 2*(t/4)≤6*s).trans room)
    rw [←measureReal_closedCircuit p] at H
    exact H.trans (measureReal_mono (narrow_closed_circuit_fits z t))
  · exact closed_blocker_from_strip hs black hm (by omega) room
  · intro t ht t₀t ts T
    let r:=canonicalCrossing T
    let C:=spacedStripColumns ht ts
    have tests (i : Fin C.size) :=
      let W:=r.prepareStrip ht ts C i
      red.reservoirTests hm (t:=t) (by omega) jbig ((by omega : 22*t≤6*s).trans room)
        _ W.peak (gridCenter t W.grid.val) W.peak_column W.center_near
    exact ⟨fun i=>(tests i).1,fun i=>(tests i).2.1,fun i=>(tests i).2.2⟩

#print axioms blocking_rectangle_exact
#print axioms fisher_from_true_strips
end KiwiLean.R404.Triangular
