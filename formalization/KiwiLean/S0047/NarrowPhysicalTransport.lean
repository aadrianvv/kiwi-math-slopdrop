import KiwiLean.S0047.NarrowPhysicalAtom
import KiwiLean.S0047.NarrowIndexedContent
namespace KiwiLean.S0047.NarrowGate
noncomputable section
open OAI.Saxl OAI.Saxl.FlagColumns Slonim
open scoped Classical
/-- Lossless interface to the actual physical double-sector theorem. Index sizes
may be presented by the target's columns, while the tag masks refer directly to
letters of the physical real-coordinate word rather than abstract colour names. -/
theorem signed_of_raw_layout {m j n d:ℕ} (size:n=(staircase m).card) (alph:d=(staircase m).colLen 0)
    {μ:YoungDiagram} (t:Tableau (staircase m).card μ) (s:Tableau n μ.transpose)
    (L:Fin (μ.transpose.colLen 0)→Fin d→ℂ) (N:Fin n→Fin d→ℝ) (u:Fin j↪Fin n) (T:Set (Fin n)) (k:ℕ)
    (separate:Disjoint (Set.range u) T) (column:∀i,(s (u i)).val.2=k)
    (bottom:∀i c,N (u i) c≠0→c.val<j)
    (free:∀i∉T,∀c,N i c≠0→c.val+j<m)
    (repeatRows:∀v:Fin j↪Fin n,Set.range v⊆T→∃a b,a≠b ∧ N (v a)=N (v b))
    (pair:∀w:Fin n→Fin d,(∀c,countWord w c=c.val+1)→
        dotProduct (wordMap L (polytabloid s)) (orbitProjection w (pure (fun i c=>(N i c:ℂ))))≠0):
    ∀p:Bool,HasSignedCyclic t p:=by
  subst n;subst d
  refine double_of_projected_narrow t s L N u T separate k column ?_ repeatRows ?_
  · intro g i nz
    have ind:=physical_color_rev m g i
    constructor
    · rintro ⟨z,rfl⟩
      have q:=bottom z _ nz
      omega
    · intro hi
      have q:=free i hi _ nz
      omega
  · exact pair (repeatedTarget m) (physical_letter_count m)
#print axioms signed_of_raw_layout
end
end KiwiLean.S0047.NarrowGate
