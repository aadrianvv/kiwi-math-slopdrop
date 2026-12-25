import KiwiLean.R404.RingOrdinarySwitch

/-! # Price the single-square switch using two positive joint reads

For any conditioning event G and any finite measure on the actual
configurations, the wanted joint probability is the difference of two
probabilities. The first requires both exterior contacts; the second
also requires an exterior crossing. All three are positive tests in
the original exterior colors. The statement does not suppose either
independence or measurability of G. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RimRead
open Set MeasureTheory KiwiLean.R398.Arm.Transform.Stop.Cardy

def both (Q : Quad) (C : Set Site) : Set Config :=
  exterior Q C Q.source (shore C) ∩ exterior Q C Q.target (shore C)

def three (Q : Quad) (C : Set Site) : Set Config :=
  both Q C ∩ exterior Q C Q.source Q.target

theorem hit_price (μ : Measure Config) [IsFiniteMeasure μ] (G : Set Config) (Q : Quad)
    (C : Set Site) :
    μ.real (G ∩ triple Q C) = μ.real (G ∩ both Q C) - μ.real (G ∩ three Q C) := by
  have E := measureReal_inter_add_sdiff (μ:=μ) (s:=G ∩ both Q C)
    (exterior_measurable Q C Q.source Q.target)
  have e : (G ∩ both Q C) \ exterior Q C Q.source Q.target = G ∩ triple Q C := by
    ext x; exact ⟨fun h => ⟨h.1.1,h.1.2,h.2⟩,fun h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩⟩
  rw [inter_assoc,e] at E
  change μ.real (G ∩ three Q C) + μ.real (G ∩ triple Q C) = μ.real (G ∩ both Q C) at E
  linarith

theorem miss_price (μ : Measure Config) [IsFiniteMeasure μ] (G : Set Config) (Q : Quad)
    (C : Set Site) :
    μ.real (G \ triple Q C) = μ.real G - μ.real (G ∩ both Q C) + μ.real (G ∩ three Q C) := by
  have E := measureReal_inter_add_sdiff (μ:=μ) (s:=G) (triple_measurable Q C)
  rw [hit_price] at E
  linarith

theorem square_hit_price (μ : Measure Config) [IsFiniteMeasure μ] (G : Set Config) (Q : Quad)
    (a : Site) (n : ℕ) (fit : boxAround a n ⊆ Q.sites)
    (off : Disjoint (boxAround a n) (Q.source ∪ Q.target)) :
    μ.real (G ∩ {w | paint (boxAround a n) true w ∈ Q.event ∧
        paint (boxAround a n) false w ∉ Q.event}) =
      μ.real (G ∩ both Q (boxAround a n)) - μ.real (G ∩ three Q (boxAround a n)) := by
  have eq : {w | paint (boxAround a n) true w ∈ Q.event ∧ paint (boxAround a n) false w ∉ Q.event} =
      triple Q (boxAround a n) := Set.ext (square_paint_switch Q a n fit off)
  rw [eq,hit_price]

#print axioms square_hit_price
#print axioms miss_price
end KiwiLean.R404.Triangular.RimRead
