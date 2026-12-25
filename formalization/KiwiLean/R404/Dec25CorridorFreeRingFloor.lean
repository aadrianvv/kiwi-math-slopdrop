import KiwiLean.R404.Dec25CorridorFreeRoadArms
import KiwiLean.R404.Dec25CorridorFourRoadFloor
import KiwiLean.R404.Dec25CorridorSeparatedCertificates

/-! A lower bound for the ordinary free-inner-fill annular denominator at
every fixed positive inner scale, without any four-arm prefactor or
alternating-arm exponent. Arbitrarily many prescribed mesh centers
are allowed provided their true local blocks are disjoint. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
open Set MeasureTheory Filter Clock KiwiLean.R398.Arm
open KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Classical Topology

theorem free_rings_floor_from_rectangles{ρ η:ℝ}
    (ip:0 < η)(thin:2*η < ρ)(k:ℕ):
    ∃ c:ℝ,0<c ∧ ∀ᶠ R:ℝ in atTop,∀A:Finset Site,A.card≤k →
      (∀i∈A,∀j∈A,i≠j→2*⌊3*ρ*R⌋₊+1≤latticeDist i j) →
        c≤(siteLaw critical).real {u:Config|∀i∈A,shiftConfig i u∈freeHole ⌊η*R⌋₊ (diskExit (ρ*R))}:=by
  obtain ⟨p,pp,pu,H⟩:=fixed_road_scale ip thin
  refine ⟨p^k,pow_pos pp _,?_⟩
  filter_upwards [H] with R S
  let h:=⌊η*R/16⌋₊
  let a:=2*h
  let t:=⌈2*ρ*R⌉₊-a
  let E:=⋂i:Fin 4,rayEvent a t h i
  obtain ⟨less,begin',corn,far,target,_,size,prob⟩:=S
  have cyl:ReadsColors (boxAround 0 (a+t)) E:=ReadsColors.iInter_same_support
    (fun i=>(road_local a t h i).mono (ray_bounds less.le i))
  have sub:E⊆freeHole ⌊η*R⌋₊ (diskExit (ρ*R)):=four_roads_free less begin' corn far target
  intro A count sep
  have off:∀i∈A,∀j∈A,i≠j→2*(a+t)<latticeDist i j:=by
    intro i hi j hj ne
    have :=sep i hi j hj ne
    change a+t≤⌊3*ρ*R⌋₊ at size
    omega
  exact ((pow_le_pow_of_le_one pp.le pu count).trans (pow_le_pow_left₀ pp.le prob _)).trans
    (translated_certificates_floor critical A E _ cyl sub off)

#print axioms free_rings_floor_from_rectangles
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
end
