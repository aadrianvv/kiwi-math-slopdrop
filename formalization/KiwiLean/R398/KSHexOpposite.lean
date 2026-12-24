import KiwiLean.R398.KSChartTrace
import KiwiLean.R398.CardyMidpoints
import KiwiLean.R398.KSDiskAngularCrossing

/-!
# Opposite closed-arc crossings by disjoint colors cannot coexist

At a shared angular endpoint the two traces would already agree
there. Otherwise their endpoints strictly alternate on the circle.
The argument also covers the branch cut at zero.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex

open Set KiwiLean.R404.Triangular Metric Real Cardy Boundary
open scoped Classical
noncomputable section

theorem opposed_traces {a b c d : ℝ} (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d) (da : d ≤ a+2*π)
    (pair : TracePair (direction a) (direction c) (direction b) (direction d)) : False := by
  obtain ⟨p,q,pc,qc,pin,qin,p₀,p₁,q₀,q₁,off⟩ := pair
  rcases ab.eq_or_lt with rfl|u
  · exact off 0 0 (p₀.trans q₀.symm)
  rcases bc.eq_or_lt with rfl|v
  · exact off 1 0 (p₁.trans q₀.symm)
  rcases cd.eq_or_lt with rfl|w
  · exact off 1 1 (p₁.trans q₁.symm)
  rcases da.eq_or_lt with e|x
  · rw [e,periodic a] at q₁
    exact off 0 1 (p₀.trans q₁.symm)
  obtain ⟨s,t,eq⟩ := alternate_angles_paths_meet pc qc pin qin u v w x p₀ p₁ q₀ q₁
  exact off s t eq

theorem opposite_closed_arc_crossings_disjoint
    {V A B : Set Site} {z : Triple} {D : Pointed V}
    (sa : A ⊆ V) (sb : B ⊆ V) (off : Disjoint A B) {a b c d : Site}
    (ha : a ∈ SC.tilesOn D (Icc 0 (z 0))) (hc : c ∈ SC.tilesOn D (Icc (z 1) (z 2)))
    (hb : b ∈ SC.tilesOn D (Icc (z 0) (z 1))) (hd : d ∈ SC.tilesOn D (Icc (z 2) (2*π)))
    (p : Walk A a c) (q : Walk B b d) : False := by
  obtain ⟨a',ea,α,⟨a₀,a₁⟩,pa⟩ := ha
  obtain ⟨b',eb,β,⟨b₀,b₁⟩,pb⟩ := hb
  obtain ⟨c',ec,γ,⟨c₀,c₁⟩,pc⟩ := hc
  obtain ⟨d',ed,δ,⟨d₀,d₁⟩,pd⟩ := hd
  have pair := site_trace_disjoint D sa sb off ea ec eb ed p q
  rw [← pa,← pc,← pb,← pd,D.relative_edge,D.relative_edge,D.relative_edge,D.relative_edge] at pair
  exact opposed_traces (a₁.trans b₀) (b₁.trans c₀) (c₁.trans d₀)
    (by linarith only [a₀,d₁]) pair

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex
