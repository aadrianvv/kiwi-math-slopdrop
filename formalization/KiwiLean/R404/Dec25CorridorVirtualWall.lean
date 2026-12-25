import KiwiLean.R404.Dec25CorridorWallBank

/-! A polygonal port may be *inside* the physical room rather than an
actual boundary of it. Near a regular face it suffices that the room
CONTAINS the outer half-patch and the bank contains the straight seam.
If a long arm from the port-neighborhood crosses into the other side
within the patch it has already hit the bank. Flooding the unused side
therefore still forces three genuine half-plane arms, in the unpainted
physical configuration. No independence or regular cutoff is used. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Set
open scoped Classical

private theorem next_y {i j:Site}(h:adjacent i j) : i.2 ≤ j.2+1 := by
  rcases h with ⟨_,e⟩|⟨_,e⟩|⟨v,e⟩
  · omega
  · have := abs_le.mp e.le; omega
  · have := abs_le.mp e.le; omega

theorem virtual_bank_miss {D P B:Set Site}{u:Config}{c x a:Site}{r t:ℕ}
    (small:x∈boxAround c r)(high:x∈upperHalf c)(step:r≤t)(far:a∉boxAround c (t+2))(pa:a∈P)
    (w:Walk (D∩openSites u) a x)
    (room:∀z∈boxAround c (t+2),z∈upperHalf c → z∈D)
    (bank:∀z∈boxAround c (t+2),z.2=c.2 → z∈B)
    (no:¬across (D∩openSites u) P B) : wallMiss c r (t+1) u := by
  obtain ⟨b,be,part⟩:=walk_first_hit_radius_prefix w.symm
    ((show latticeDist c x≤r from small).trans (show r≤t+2 by omega)) far
  refine ⟨x,small,b,fun o=>?_,?_,?_⟩
  · have h:latticeDist c b≤t+1:=o;omega
  · rcases part.stay_or_first_exit high with yes | ⟨v,j,pre,edge,_,out⟩
    · apply yes.mono
      rintro j ⟨⟨⟨_,color⟩,bd⟩,inside⟩
      exact ⟨⟨color,inside⟩,bd⟩
    · exfalso
      have yy:c.2≤v.2:=pre.target_mem.2
      have zz:¬c.2≤j.2:=out
      have vd:=next_y edge
      exact no ⟨a,pa,v,bank v pre.target_mem.1.2 (by omega),
        w.trans (pre.mono (fun _ z=>z.1.1))⟩
  · intro j line hit
    have inside:j∈boxAround c (t+2):=hit.target_mem.2
    have push : Walk (D∩openSites u) x j := by
      apply hit.mono
      rintro z ⟨⟨color,top⟩,bd⟩
      exact ⟨room z bd top,color⟩
    exact no ⟨a,pa,j,bank j inside line,w.trans push⟩

theorem virtual_bank_read {D P B A:Set Site}{u:Config}{C:Finset Site}{r t:ℕ}
    (step:r≤t) (thick:B⊆A)
    (cover:∀x∈A,x∈D → x∈B ∨ ∃c∈C,x∈boxAround c r ∧ x∈upperHalf c)
    (room:∀c∈C,∀z∈boxAround c (t+2),z∈upperHalf c → z∈D)
    (bank:∀c∈C,∀z∈boxAround c (t+2),z.2=c.2 → z∈B)
    (far:∀c∈C,Disjoint P (boxAround c (t+2)))
    (safe:∀c∈C,¬wallMiss c r (t+1) u) :
    across (D∩openSites u) P A ↔ across (D∩openSites u) P B := by
  constructor
  · rintro ⟨a,pa,x,near,w⟩
    by_contra no
    rcases cover _ near w.target_mem.1 with old|⟨c,hc,small,high⟩
    · exact no ⟨_,pa,_,old,w⟩
    exact safe _ hc (virtual_bank_miss small high step (fun h=>disjoint_left.mp (far c hc) pa h)
      pa w (room c hc) (bank c hc) no)
  · rintro ⟨a,pa,b,bb,w⟩
    exact ⟨a,pa,b,thick bb,w⟩

#print axioms virtual_bank_miss
#print axioms virtual_bank_read
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end

