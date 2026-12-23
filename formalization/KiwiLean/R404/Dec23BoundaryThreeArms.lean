import KiwiLean.R404.Dec23TwoWiredWalls
/-! Genuine three-arm flanks up to the original outer edge of the
unordered four-box test. The centre hole is not changed. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set Function Pivotal RectPivotal GPSLocal
open scoped Classical

theorem boundary_three_away_defect {w:Config}{c:Site}{T s t:ℕ}(x:Board c T)(Z:Finset (Board c T))
    (hit:connects (boxAround c T) (boxAround c 1) {y|latticeDist c y=T} (update (kill Z w) x.val true))
    (miss:¬connects (boxAround c T) (boxAround c 1) {y|latticeDist c y=T} (update (kill Z w) x.val false))
    (T1:1≤T)(s3:3≤s)(st:s≤t)(far:t+2<latticeDist c x.val)
    (safe:Disjoint (boxAround x.val t∩(boxAround x.val (s-1))ᶜ) (Subtype.val '' (Z:Set (Board c T)))):
    ThreeAnnulus w x.val s t:=by
  let D:=boxAround c T
  let R:=t+2
  let field:=flood D (kill Z w)
  have extend(b:Bool):connects D (boxAround c 1) {y|latticeDist c y=T} (update (kill Z w) x.val b) ↔
      connects univ (boxAround c 1) {y|latticeDist c y=T+R} (update field x.val b):=by
    have Q:=flood_extends_target (c:=c) (w:=update (kill Z w) x.val b) T1 (show 0<R by dsimp only [R];omega)
    rwa [flood_update x.property] at Q
  have away:Disjoint (boxAround x.val (t+1)) (boxAround c 1∪{y|latticeDist c y=T+R}):=by
    apply disjoint_left.mpr
    intro y inY side
    have d:latticeDist x.val y≤t+1:=inY
    rcases side with part|part
    · have h:=latticeDist_triangle c y x.val
      rw [latticeDist_comm y x.val] at h
      have small:latticeDist c y≤1:=part
      omega
    · have h:=latticeDist_triangle c x.val y
      have small:latticeDist c x.val≤T:=x.property
      have goal:latticeDist c y=T+(t+2):=part
      omega
  obtain ⟨Q⟩:=closed_pair_bundle (protected_pivot_arms (by omega:2≤t) (subset_univ _) away ((extend true).mp hit) (fun h=>miss ((extend false).mpr h))).2
  let C:=recut Q (by omega:2<s) st
  have black:Nonempty (ColorArmBundle (Fin 2) (fun _=>{z|w z=false} ∩ (boxAround x.val (s-1))ᶜ) x.val s t):=by
    refine ⟨{C with colored:=?_}⟩
    intro i y hy
    have h:=C.colored i hy
    have ne:y≠x.val:=by intro e;apply h.1.2;rw [e];simp [boxAround,latticeDist_self]
    have off:y∉Subtype.val '' (Z:Set (Board c T)):=fun hz=>disjoint_left.mp safe ⟨h.2,h.1.2⟩ hz
    have black:field y=false:=by simpa only [mem_ofPred_eq,Function.update_of_ne ne] using h.1.1
    have inside:y∈D:=by
      by_contra absent
      simp [field,flood,absent] at black
    have trueBlack:w y=false:=by simpa only [field,flood,ite_eq_left inside,kill,ite_eq_right off] using black
    exact ⟨⟨trueBlack,h.1.2⟩,h.2⟩
  have originalFar:Disjoint (boxAround x.val t) (boxAround c 1):=by
    apply disjoint_left.mpr
    intro y hy hb
    exact disjoint_left.mp away ((show latticeDist x.val y≤t from hy).trans (Nat.le_succ t)) (Or.inl hb)
  obtain ⟨A⟩:=genuine_far_terminal x Z hit miss (by omega) st (Or.inl originalFar)
  exact ⟨annularJoin A black.some⟩

#print axioms boundary_three_away_defect
end KiwiLean.R404.Triangular.ArmMenger