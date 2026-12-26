import KiwiLean.R404.Dec26RankedRoadOriginalRings
import KiwiLean.R404.Dec25CorridorFourRoadFloor
import KiwiLean.R404.Dec25CorridorSeparatedCertificates

/-! Uniform positive mass for the genuine finite family of original
alternating disk-route conditions, including their topological
no-pairing predicate. Only four local iid critical RSW road
certificates are made independent, never the queried observations. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
open Set MeasureTheory Filter Clock KiwiLean.R398.Arm
open scoped Classical Topology

def genuineDiskRings (R:ℝ)(s:ℕ)(A:Finset Site):Set Config:=
  {u|∀i∈A,Nonempty (ActualDiskRoutes R s (shiftConfig i u))}

theorem separated_actual_rings_power {ρ η:ℝ}(ip:0<η)(thin:2*η<ρ):
    ∃ p:ℝ,0<p ∧ p≤1 ∧ ∀ᶠ R:ℝ in atTop,∀A:Finset Site,
     (∀i∈A,∀j∈A,i≠j→2*⌊3*ρ*R⌋₊+1≤latticeDist i j)→
        p^A.card≤(siteLaw critical).real (genuineDiskRings (ρ*R) ⌊η*R⌋₊ A):=by
  obtain ⟨p,pp,pu,H⟩:=fixed_road_scale ip thin
  refine ⟨p,pp,pu,?_⟩
  filter_upwards [H] with R S
  let h:=⌊η*R/16⌋₊
  let a:=2*h
  let t:=⌈2*ρ*R⌉₊-a
  let E:=⋂i:Fin 4,rayEvent a t h i
  obtain ⟨less,begin',_,far,target,actual,size,prob⟩:=S
  have cyl:ReadsColors (boxAround 0 (a+t)) E:=ReadsColors.iInter_same_support
    (fun i=>(road_local a t h i).mono (ray_bounds less.le i))
  have sub:E⊆{u|Nonempty (ActualDiskRoutes (ρ*R) ⌊η*R⌋₊ u)}:=
    four_roads_original_ring less begin' far target actual
  intro A sep
  have off:∀i∈A,∀j∈A,i≠j→2*(a+t)<latticeDist i j:=by
    intro i hi j hj ne
    have :=sep i hi j hj ne
    change a+t≤⌊3*ρ*R⌋₊ at size
    omega
  exact (pow_le_pow_left₀ pp.le prob _).trans
    (translated_certificates_floor critical A E _ cyl sub off)

theorem separated_actual_rings_floor {ρ η:ℝ}(ip:0<η)(thin:2*η<ρ)(k:ℕ):
    ∃ c:ℝ,0<c ∧ ∀ᶠ R:ℝ in atTop,∀A:Finset Site,A.card≤k→
     (∀i∈A,∀j∈A,i≠j→2*⌊3*ρ*R⌋₊+1≤latticeDist i j)→
        c≤(siteLaw critical).real (genuineDiskRings (ρ*R) ⌊η*R⌋₊ A):=by
  obtain ⟨p,pp,pu,all⟩:=separated_actual_rings_power ip thin
  refine ⟨p^k,pow_pos pp _,?_⟩
  filter_upwards [all] with R hit
  exact fun A hk sep=>(pow_le_pow_of_le_one pp.le pu hk).trans (hit A sep)

#print axioms separated_actual_rings_power
#print axioms separated_actual_rings_floor
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
end
