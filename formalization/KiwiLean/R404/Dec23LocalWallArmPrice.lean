import KiwiLean.R404.Dec23LocalBulkArmPrice
import KiwiLean.R404.Dec23TwoWiredWalls
/-! Along either original wall use the true wired-annulus three-arm
alternative on every run missing all occupied cut sites. This covers
arbitrary k, without a location or scale-counting penalty. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set MeasureTheory Pivotal RectPivotal GPSLocal ArmScaleCost
open scoped ENNReal Classical BigOperators

def threeRun (x:Site)(R:ℕ→ℕ)(i t:ℕ):Set Config :=
  if i=t then univ else {w|ThreeAnnulus w x (R i) (R t-1)}

theorem three_reads_grid (x:Site)(R:ℕ→ℕ):RunReads (runBoard x R) (threeRun x R):=by
  intro i t _
  by_cases eq:i=t
  · rw [threeRun,ite_eq_left eq];exact fun _ _ _=>Iff.rfl
  · rw [threeRun,ite_eq_right eq];exact reads_threeAnnulus _ _ _

theorem clear_annulus_from_inventory {c:Site}{T i t N:ℕ}(x:Board c T)(Z:Finset (Board c T))
    (R:ℕ→ℕ)(up:Monotone R)(r0:0<R 0)(it:i<t)(tN:t≤N)
    (clean:Disjoint (Finset.Ico i t) (deadLayers x Z R N)):
    Disjoint (runBoard x.val R i t) (Subtype.val '' (Z:Set (Board c T))):=by
  apply disjoint_left.mpr
  rintro _ hg ⟨u,mem,rfl⟩
  have maxD:latticeDist x.val u.val≤R t-1:=hg.1
  have minD:¬latticeDist x.val u.val≤R i-1:=hg.2
  have zpos:=r0.trans_le (up (Nat.zero_le t))
  have bracket:=finite_bracket R (show i≤t-1 by omega) (by omega:R i≤latticeDist x.val u.val)
    (show latticeDist x.val u.val<R (t-1+1) by rw [show t-1+1=t by omega];omega)
  obtain ⟨h,ih,hj,dlo,dhi⟩:=bracket
  have dead:h∈deadLayers x Z R N:=Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),u,mem,dlo,dhi⟩
  exact Finset.disjoint_left.mp clean (Finset.mem_Ico.mpr ⟨ih,by omega⟩) dead

theorem compressed_edge_flag {c:Site}{r T k N m:ℕ}(v:Board c T)(R:ℕ→ℕ)
    (budget:k≤m+1)(rp:0<r)(rT:r≤T)(up:StrictMono R)(r0:3≤R 0)
    (ports:Disjoint (boxAround v.val (R N)) (innerPort c r))
    (far:Disjoint (boxAround v.val (R N)) (boxAround c r) ∨ Disjoint (boxAround v.val (R N)) {y|latticeDist c y=T}):
    shellTimeFlag k c r T v.val ⊆ compressed (threeRun v.val R) (threeRun v.val R) m 0 N:=by
  intro w flag
  obtain ⟨inside,Z,count,_,_,hit,miss⟩:=annular_pivot_exact_defects v flag.1 flag.2
  let B:=deadLayers v Z R N
  have within:B⊆Finset.Ico 0 N:=by
    rw [Finset.Nat.Ico_zero_eq_range]
    exact Finset.filter_subset _ _
  have small:B.card≤m:=(dead_card v Z up.monotone N).trans (by omega)
  have pay(a b:ℕ)(ab:a≤b)(bt:b≤N)(cl:Disjoint (Finset.Ico a b) B):w∈threeRun v.val R a b:=by
    by_cases eq:a=b
    · simp [threeRun,eq]
    rw [threeRun,ite_eq_right eq]
    have lt:a<b:=lt_of_le_of_ne ab eq
    have a3:3≤R a:=r0.trans (up.monotone (Nat.zero_le a))
    have top:R a≤R b-1:=by have z:=up lt;omega
    have b0:=r0.trans (up.monotone (Nat.zero_le b))
    have inc:boxAround v.val (R b-1+1) ⊆ boxAround v.val (R N):=by
      intro y hy
      exact (show latticeDist v.val y≤R b-1+1 from hy).trans (by have z:=up.monotone bt;omega)
    have inc':boxAround v.val (R b-1) ⊆ boxAround v.val (R N):=by
      intro y hy;exact (show latticeDist v.val y≤R b-1 from hy).trans ((Nat.sub_le _ _).trans (up.monotone bt))
    exact true_three_near_either_wall v Z rp rT inside hit miss a3 top (ports.mono_left inc)
      (far.imp (fun h=>h.mono_left inc') (fun h=>h.mono_left inc'))
      (clear_annulus_from_inventory v Z R up.monotone (by omega) lt bt cl)
  apply compressed_of_evidence _ _ m (Nat.zero_le _) within small
  · exact fun a b _ ab bt cl _=>pay a b ab bt cl
  · exact fun a b _ ab bt cl _=>pay a b ab bt cl

theorem local_wall_annular_pivot_price {c:Site}{r T k N m:ℕ}(v:Board c T)(R:ℕ→ℕ)
    (budget:k≤m+1)(rp:0<r)(rT:r≤T)(up:StrictMono R)(r0:3≤R 0)
    (ports:Disjoint (boxAround v.val (R N)) (innerPort c r))
    (far:Disjoint (boxAround v.val (R N)) (boxAround c r) ∨ Disjoint (boxAround v.val (R N)) {y|latticeDist c y=T})
    (p:Icc (0:ℝ) 1){A b θ:ℝ}(A0:0≤A)(b0:0≤b)(bθ:b<θ)
    (three:RunPower p N (threeRun v.val R) A b):
    (siteLaw p).real (shellTimeFlag k c r T v.val)≤suffixBudget A (θ-b) m*θ^N:=by
  have included:=compressed_edge_flag v R budget rp rT up r0 ports far
  have bound:=pure_run_power (nested_run_board v.val up.monotone) p N _ (three_reads_grid v.val R)
    A0 b0 bθ three m 0 N (Nat.zero_le _) le_rfl
  exact (measureReal_mono included (measure_ne_top _ _)).trans (by simpa only [Nat.sub_zero] using bound)

#print axioms clear_annulus_from_inventory
#print axioms compressed_edge_flag
#print axioms local_wall_annular_pivot_price
end KiwiLean.R404.Triangular.ArmMenger