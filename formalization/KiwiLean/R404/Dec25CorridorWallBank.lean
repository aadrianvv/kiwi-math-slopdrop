import KiwiLean.R404.Dec25CorridorWallContact
import KiwiLean.R404.RingWiredExterior

/-! A basic source of ordinary component observables: replace the sharp
one-lattice-layer polygon-side port by a positive-width approach. Its
only discrepancy near a straight segment is a genuine missed-wall
configuration, on the same unsurgered sample and in the original window. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Set
open scoped Classical

theorem near_bank_miss {D P B:Set Site}{u:Config}{c x a:Site}{r t:ℕ}
    (small:x∈boxAround c r)(step:r≤t)(far:a∉boxAround c (t+2))(pa:a∈P)
    (w:Walk (D∩openSites u) a x)
    (straight:∀z∈boxAround c (t+2),z∈D ↔ z∈upperHalf c)
    (bank:∀z∈boxAround c (t+2),z.2=c.2 → z∈B)
    (no:¬across (D∩openSites u) P B) : wallMiss c r (t+1) u := by
  obtain ⟨b,be,part⟩:=walk_first_hit_radius_prefix w.symm
    ((show latticeDist c x≤r from small).trans (show r≤t+2 by omega)) far
  refine ⟨x,small,b,fun e=>?_,part.mono ?_,?_⟩
  · have h:latticeDist c b≤t+1:=e; omega
  · rintro z ⟨⟨d,o⟩,inside⟩
    exact ⟨⟨o,(straight z inside).mp d⟩,inside⟩
  · intro j line hit
    have inside:j∈boxAround c (t+2):=hit.target_mem.2
    have good : Walk (D ∩ openSites u) x j := by
      apply hit.mono
      intro z hz
      exact ⟨(straight z hz.2).mpr hz.1.2,hz.1.1⟩
    exact no ⟨a,pa,j,bank j inside line,w.trans good⟩

theorem wall_bank_read {D P B A:Set Site}{u:Config}{C:Finset Site}{r t:ℕ}
    (step:r≤t) (thick:B⊆A)
    (cover:∀x∈A,x∈D → x∈B ∨ ∃c∈C,x∈boxAround c r)
    (localShape:∀c∈C,∀z∈boxAround c (t+2),z∈D ↔ z∈upperHalf c)
    (bank:∀c∈C,∀z∈boxAround c (t+2),z.2=c.2 → z∈B)
    (far:∀c∈C,Disjoint P (boxAround c (t+2)))
    (safe:∀c∈C,¬wallMiss c r (t+1) u) :
    across (D∩openSites u) P A ↔ across (D∩openSites u) P B := by
  constructor
  · rintro ⟨a,pa,x,near,w⟩
    by_contra no
    rcases cover _ near w.target_mem.1 with old|⟨c,hc,small⟩
    · exact no ⟨_,pa,_,old,w⟩
    exact safe _ hc (near_bank_miss small step (fun h=>disjoint_left.mp (far c hc) pa h)
      pa w (localShape c hc) (bank c hc) no)
  · rintro ⟨a,pa,b,bb,w⟩
    exact ⟨a,pa,b,thick bb,w⟩

#print axioms near_bank_miss
#print axioms wall_bank_read
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end
