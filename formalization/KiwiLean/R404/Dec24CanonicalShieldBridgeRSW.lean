import KiwiLean.R404.TriangularOrdinaryShieldRoot
import KiwiLean.R398.RSWStripGeometry

/-! Read literal canonical shield bridges from ordinary bounded-aspect
horizontal rectangle crossings. The starting and terminal sites really
belong to the inner core boxes and the entire walk stays in the exact
specified support. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Set Filter MeasureTheory
open scoped Classical

theorem literalShieldBridge_of_horizontal {l : ℕ} (i : ShieldOpenIndex) (hi : i.1 ≠ 0) :
    horizontalRect (8*i.2*(l:ℤ)) 0 (8*l) (l/4) ⊆ (literalShieldBridgeTest l i).event := by
  rintro ω ⟨x,y,hx,hy,W⟩
  have xa := W.1.2
  have ya := (Walk.target_mem W).2
  have nL : (0:ℤ) ≤ (l:ℤ) := by positivity
  have qL : ((l/4:ℕ):ℤ) ≤ (l:ℤ) := by exact_mod_cast Nat.div_le_self l 4
  have next : (8*i.2*(l:ℤ))+(8*l:ℕ) = 8*(i.2+1)*(l:ℤ) := by push_cast; ring
  refine ⟨x,?_,y,?_,?_⟩
  · simp only [boxAround_eq_prod,Set.mem_prod,Set.mem_Icc,shieldCenter,zero_sub,zero_add]
    have hx2 : (0:ℤ)≤x.2 ∧ x.2≤(l/4:ℕ) := by
      simpa only [Set.mem_Icc,zero_add] using xa.2
    rw [hx]
    omega
  · simp only [boxAround_eq_prod,Set.mem_prod,Set.mem_Icc,shieldCenter,zero_sub,zero_add]
    have hy2 : (0:ℤ)≤y.2 ∧ y.2≤(l/4:ℕ) := by
      simpa only [Set.mem_Icc,zero_add] using ya.2
    rw [hy,next]
    omega
  · apply W.mono
    intro z hz
    refine ⟨hz.1,?_⟩
    change z∈(literalShieldBridgeTest l i).sites
    rw [literalShieldBridgeTest,SupportedColorTest.openWalkTest,Set.Finite.mem_toFinset]
    rw [shieldOpenWindow,ite_eq_right hi]
    obtain ⟨⟨zl,zr⟩,⟨zd,zu⟩⟩ := hz.2
    change (8*i.2-2)*(l:ℤ) ≤ z.1 ∧ z.1 ≤ (8*i.2+10)*(l:ℤ) ∧
      -2*(l:ℤ)≤ z.2 ∧ z.2≤2*(l:ℤ)
    change 8*i.2*(l:ℤ)≤z.1 at zl
    change z.1≤8*i.2*(l:ℤ)+(8*l:ℕ) at zr
    change 0≤z.2 at zd
    have zu' : z.2≤(l/4:ℕ) := by simpa only [zero_add] using zu
    push_cast at zr
    refine ⟨by linarith,by linarith,by omega,by omega⟩

theorem rootBridge_same_event (l : ℕ) :
    (literalRootBridgeTest l).event = (literalShieldBridgeTest l ((1,0):ShieldOpenIndex)).event := by
  ext ω
  unfold literalRootBridgeTest literalShieldBridgeTest SupportedColorTest.openWalkTest
  have zero : (0:Site) = (0,0) := rfl
  simp [shieldOpenWindow,shieldRootWindow,shieldCenter,Set.Finite.coe_toFinset,zero]

theorem literalRootBridge_of_horizontal (l : ℕ) :
    horizontalRect 0 0 (8*l) (l/4) ⊆ (literalRootBridgeTest l).event := by
  rw [rootBridge_same_event]
  simpa using literalShieldBridge_of_horizontal (l:=l) ((1,0):ShieldOpenIndex) (by decide)

theorem canonicalBridge_aspect {l:ℕ} (hl:20≤l) : 0<l/4 ∧ 8*l≤40*(l/4) := by omega

#print axioms literalShieldBridge_of_horizontal
#print axioms literalRootBridge_of_horizontal
end KiwiLean.R404.Triangular
end
