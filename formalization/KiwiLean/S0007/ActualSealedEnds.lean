import KiwiLean.S0007.MaximizerTwoCorePath
import KiwiLean.S0007.NearCoreForcing

/-! No shape assumption: turn the two actual near-maximizer fibers into
sealed cliques by the quantitative edge-addition improvement argument. -/
namespace KiwiLean.S0007
noncomputable section
open Finset Electrical
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]

/-- At each end the actual retained seed loses only 1800 sqrt n vertices,
is contained in a true clique, and every outsider has fewer than ceil(2 sqrt n)
neighbors in the whole seal. The two orientations use the same maximizing
graph, not a change of maximizer. -/
theorem actual_two_sealed_ends (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) (x : V) {q : ℝ} {h : ℕ}
    (hq : 10^10≤q) (hn : (Fintype.card V:ℝ)=q^4)
    (hH : q^2≤h) (hH' : (h:ℝ)≤q^2+1) (hm : IsGlobalKemenyMaximizer G hc x)
    {L : Finset (heavyGraph G h).ConnectedComponent}
    {α β : (heavyGraph G h).ConnectedComponent} {u v : V} {p : G.Walk u v}
    (P0 : PhysicalCorePath G hc q h L α β p) :
    let A := clusterFiber G h α
    let B := clusterFiber G h β
    let P := pruned G A ⌈(Fintype.card V:ℝ)/20⌉₊
    let Q := pruned G B ⌈(Fintype.card V:ℝ)/20⌉₊
    let S := corridorSeal G P
    let T := corridorSeal G Q
    ((A.card:ℝ)-P.card≤1800*q^2 ∧ P⊆S ∧ G.IsClique (S:Set V) ∧
      (∀ a∈P,∀ y∈S,G.dist a y≤1) ∧ (∀ z∉S,(S.filter (G.Adj z)).card<⌈2*q^2⌉₊)) ∧
    ((B.card:ℝ)-Q.card≤1800*q^2 ∧ Q⊆T ∧ G.IsClique (T:Set V) ∧
      (∀ b∈Q,∀ y∈T,G.dist b y≤1) ∧ (∀ z∉T,(T.filter (G.Adj z)).card<⌈2*q^2⌉₊)) := by
  classical
  let n : ℝ := Fintype.card V
  let a := activeCellSizes G h
  let W := heavyCellWeights G h
  let A := clusterFiber G h α
  let B := clusterFiber G h β
  let M := volume (ofGraph G hc)
  let aL := ∑ i∈L,a i
  let aR := ∑ i∈Lᶜ,a i
  let k := ⌈2*q^2⌉₊
  have np : 0≤n := Nat.cast_nonneg _
  have qp : 0<q := by linarith only [hq]
  have hh : 0<h := by exact_mod_cast ((sq_pos_of_pos qp).trans_le hH)
  have kbd : 2*q^2≤(k:ℝ) := Nat.le_ceil _
  have al : 0≤aL := sum_nonneg fun i _ ↦ Nat.cast_nonneg _
  have ar : 0≤aR := sum_nonneg fun i _ ↦ Nat.cast_nonneg _
  have al' : aL≤335*n/1000 := P0.pair.left_side_upper.trans (by linarith only [np])
  have ar' : aR≤335*n/1000 := P0.pair.right_side_upper.trans (by linarith only [np])
  have la : 332*n/1000≤A.card := by
    change 332*n/1000≤((clusterFiber G h α).card:ℝ)
    rw [P0.left_card]
    exact (by linarith only [np] : 332*n/1000≤3329*n/10000).trans P0.pair.left_size_lower
  have lb : 332*n/1000≤B.card := by
    change 332*n/1000≤((clusterFiber G h β).card:ℝ)
    rw [P0.right_card]
    exact (by linarith only [np] : 332*n/1000≤3329*n/10000).trans P0.pair.right_size_lower
  have dfA : (A.card:ℝ)^2-W α≤90*q^6 := by
    change ((clusterFiber G h α).card:ℝ)^2-W α≤_
    rw [P0.left_card];exact P0.pair.left_missing
  have dfB : (B.card:ℝ)^2-W β≤90*q^6 := by
    change ((clusterFiber G h β).card:ℝ)^2-W β≤_
    rw [P0.right_card];exact P0.pair.right_missing
  obtain ⟨mb,wp⟩ := actual_degree_mass_caps G hc h L P0.weight_sq
  obtain ⟨mcap,wa⟩ := extracted_mass_caps hq hn hH' al ar al' ar' mb la dfA
  obtain ⟨_,wb⟩ := extracted_mass_caps hq hn hH' al ar al' ar' mb lb dfB
  have wa' := wa.trans (wp α)
  have wb' := wb.trans (wp β)
  have hmax : ∀ i j, randomTarget (ofGraph (G ⊔ SimpleGraph.edge i j)
      (hc.mono le_sup_left)) x≤randomTarget (ofGraph G hc) x := by
    intro i j
    exact hm (G ⊔ SimpleGraph.edge i j) _ (hc.mono le_sup_left)
  have leftForce := explicit_near_core_forcing G hc A B p P0.left_mem P0.right_mem
    P0.minimal x q h k hh hq hn hH hH' kbd mcap wb' P0.length_lower P0.omitted_le hmax
  have revlen : 332*n/1000≤p.reverse.length := by simpa only [SimpleGraph.Walk.length_reverse] using P0.length_lower
  have rightForce := explicit_near_core_forcing G hc B A p.reverse P0.right_mem P0.left_mem
    P0.reverse_minimal x q h k hh hq hn hH hH' kbd mcap wa' revlen P0.reverse_omitted_le hmax
  exact ⟨realized_pruned_seal G h α q hq hn la dfA leftForce,
    realized_pruned_seal G h β q hq hn lb dfB rightForce⟩

#print axioms actual_two_sealed_ends
end
end KiwiLean.S0007
