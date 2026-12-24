import KiwiLean.R404.Dec24GPSWiredRealOffset

/-! Rounding both centers, the block radius, and its outer disk is
harmless. These deterministic inclusions hold on the very same
configuration, before any percolation estimates or weak limits. -/
noncomputable section
namespace KiwiLean.R404.GPSOccupation
open Set Filter Real Metric MeasureTheory ProbabilityTheory KiwiLean.R404.Triangular KiwiLean.R398.Arm
open KiwiLean.R404.Triangular.RecordCross
open scoped ENNReal Topology

theorem constrict_offset_connection {R l b l' b':ℝ} {z o z' o':PhysicalPlane}
    (ll : l+dist z z'≤l') (bb : b'+dist o o'≤b) {ω:Config} :
    shortcutConnection R (closedBall z l) (shortcutClosedExterior o b) ω →
      shortcutConnection R (closedBall z' l') (shortcutClosedExterior o' b') ω := by
  rintro ⟨x,y,hx,hy,W⟩
  refine ⟨x,y,?_,?_,W⟩
  · exact (dist_triangle _ z _).trans ((add_le_add (mem_closedBall.mp hx) (le_refl (dist z z'))).trans ll)
  · change b'≤dist (scaledEquilateral R y) o'
    change b≤dist (scaledEquilateral R y) o at hy
    have d:=dist_triangle (scaledEquilateral R y) o' o
    rw [dist_comm o' o] at d
    linarith only [bb,hy,d]

theorem moving_wired_offset_geometry {R:ℕ→ℝ} (rp:∀n,0<R n) (grow:Tendsto R atTop atTop)
    {Z O:ℕ→PhysicalPlane} {z o:PhysicalPlane} (hz:Tendsto Z atTop (𝓝 z)) (ho:Tendsto O atTop (𝓝 o))
    {u v:ℕ→ℝ} {r b:ℝ} (hr:Tendsto u atTop (𝓝 r)) (hb:Tendsto v atTop (𝓝 b))
    (room:r+dist z o<b) :
    (∀s<r,∀ᶠ n in atTop,{ω|shortcutConnection (R n) (closedBall z s) (shortcutClosedExterior o (r+b-s)) ω}
        ⊆ wiredMeets (locatedDisk (R n) (O n) (v n)) (locatedDisk (R n) (Z n) (u n))) ∧
    (∀s>r,∀ᶠ n in atTop,wiredMeets (locatedDisk (R n) (O n) (v n)) (locatedDisk (R n) (Z n) (u n))
        ⊆ {ω|shortcutConnection (R n) (closedBall z s) (shortcutClosedExterior o (r+b-s)) ω}) := by
  have inv : Tendsto (fun n=>(R n)⁻¹) atTop (𝓝 (0:ℝ)):=tendsto_inv_atTop_zero.comp grow
  have mz : Tendsto (fun n=>dist (Z n) z) atTop (𝓝 0):=by simpa only [dist_self] using hz.dist (tendsto_const_nhds (x:=z))
  have mo : Tendsto (fun n=>dist (O n) o) atTop (𝓝 0):=by simpa only [dist_self] using ho.dist (tendsto_const_nhds (x:=o))
  have inner : ∀ᶠ n in atTop,u n+dist (Z n) (O n)<v n:=Filter.Tendsto.eventually_lt
    (hr.add (hz.dist ho)) hb room
  constructor
  · intro s hs
    have l : ∀ᶠ n in atTop,s+dist (Z n) z<u n:= Filter.Tendsto.eventually_lt
      ((tendsto_const_nhds (x:=s)).add mz) hr (by simpa only [add_zero] using hs)
    have h : ∀ᶠ n in atTop,v n+(R n)⁻¹+dist (O n) o<r+b-s:=
      Filter.Tendsto.eventually_lt ((hb.add inv).add mo) tendsto_const_nhds (by linarith only [hs])
    filter_upwards [inner,l,h] with n room' l' h'
    intro ω path
    apply (offset_wired_sandwich (rp n) (Z n) (O n) room'.le ω).1
    exact constrict_offset_connection (by simpa only [dist_comm (Z n) z] using l'.le)
      (by simpa only [dist_comm (O n) o] using h'.le) path
  · intro s hs
    have l : ∀ᶠ n in atTop,u n+dist (Z n) z<s:=Filter.Tendsto.eventually_lt
      (hr.add mz) tendsto_const_nhds (by simpa only [add_zero] using hs)
    have h : ∀ᶠ n in atTop,r+b-s+dist (O n) o<v n-(R n)⁻¹:=
      Filter.Tendsto.eventually_lt ((tendsto_const_nhds (x:=r+b-s)).add mo) (hb.sub inv) (by linarith only [hs])
    filter_upwards [inner,l,h] with n room' l' h'
    intro ω hit
    exact constrict_offset_connection l'.le h'.le ((offset_wired_sandwich (rp n) (Z n) (O n) room'.le ω).2 hit)

#print axioms moving_wired_offset_geometry
end KiwiLean.R404.GPSOccupation
end

