import KiwiLean.R404.Dec23SeparatedTerminalGeometry
/-! Genuine finite trimming by ordinary unweighted terminals. A missing
weighted root on the retained size band is certified by either a short
root component or a true far root arm. Conversely any accepted root
belongs to its actual full finite cluster, even for p greater than pc. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory KiwiLean.R398.Arm Pivotal TerminalArea
open scoped ENNReal symmDiff Classical
variable {ι:Type*} [Fintype ι]

def outerTerminal (c:Site)(M:ℕ):Set Site:={w|M≤latticeDist c w}

theorem axis_rim_in_terminal (c:Site)(M:ℕ):
    occupiedRim (boxAround c M)⊆outerTerminal c M:=by
  rintro a ⟨inside,b,step,out⟩
  have H:=latticeDist_triangle c a b
  have near:=adjacent_latticeDist_le_one step
  change M≤latticeDist c a
  change ¬latticeDist c b≤M at out
  omega

theorem signed_read_on_trimmed_root (ω:Config)(c z:Site){frame:Set Site}{d0 L m N:ℕ}
    (root:latticeDist c z≤d0)(big:d0+m≤N)(pad:boxAround c N⊆frame)
    (Q:ι→Set Site)(o:ι→PhysicalPlane)(cells:Finset ι){d e:ℝ}
    (radius:∀i∈cells,∀w∈Q i,dist (equilateral w) (o i)≤e)
    (cover:∀w∈sitePiece (openSites ω∩frame) z,∃i∈cells,w∈Q i)
    (fine:2*(d+2*e)≤(L:ℝ))(arm:ω∈fullPlaneArm z L)(stop:ω∉fullPlaneArm z m):
    Disjoint (sitePiece (openSites ω∩frame) z) (outerTerminal c N) ∧
      separatedHit (terminalSignature (openSites ω∩frame) Q) (separatedTerminalPairs cells o d) z:=by
  have miss:=finite_arm_misses_outer_gate ω root stop (F:=frame) (E:=outerTerminal c N) (fun _ hw=>big.trans hw)
  have eq:=sealed_piece_is_unrestricted (show z∈boxAround c N from root.trans (by omega)) pad
    (miss.mono_right (axis_rim_in_terminal c N))
  exact ⟨miss,(true_guard_diameter (openSites ω∩frame) z Q o cells radius cover).2
    (root_arm_qualifies_diameter ω z arm eq.1 fine)⟩

theorem actual_volume_at_outer_miss (ω:Config)(c z:Site){N:ℕ}{F:Set Site}
    (inner:latticeDist c z≤N)(pad:boxAround c N⊆F)
    (miss:Disjoint (sitePiece (openSites ω∩F) z) (outerTerminal c N)):
    clusterVolume (shiftConfig z ω)=
      ((((finite_boxAround c N).toFinset.filter (fun y=>y∈sitePiece (openSites ω∩F) z)).card:ℕ∞)):=by
  let D:Finset Site:=(finite_boxAround c N).toFinset
  have E:(D:Set Site)=boxAround c N:=Set.Finite.coe_toFinset _
  exact sealed_true_cluster_size ω D (by change z∈(D:Set Site);rwa [E]) (E.symm ▸ pad)
    (by change Disjoint _ (occupiedRim (D:Set Site)); rw [E];exact miss.mono_right (axis_rim_in_terminal c N))

#print axioms signed_read_on_trimmed_root
#print axioms actual_volume_at_outer_miss
end KiwiLean.R404.Triangular.RecordCross
end
