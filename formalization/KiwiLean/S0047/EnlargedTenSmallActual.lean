import KiwiLean.S0047.EnlargedTenSmallProfiles
import KiwiLean.S0047.BalancedArmCertifiedSeeds

/-! The short residual profiles take a direct allocation after the
two reserves. At radius seven the odd column is deleted, so the load
of three is placed in the last column. At eight both loads are four. -/
namespace KiwiLean.S0047.TenWide
noncomputable section
open OAI.Saxl Adaptive Marked YoungDiagram ShortTail Greedy Shape Shape.ArmPacket TwelveResidual

private def loads (r : ℕ) : List ℕ :=
  if r = 7 then [4,0,0,0,0,3] else [4,4,0,0,0,0,0]

private def checked (r a b : ℕ) (raw : List ℕ) : Prop :=
  let ys := loads r
  let xs := skipColumn raw (paritySkip r)
  let z := deleted r raw
  let B := 31+r%2-z
  B+5+z = 36+r%2 ∧ r%2 ≤ z ∧
    loadCheck ys (xs.map (min 4)) = true ∧ ys.sum = r ∧ (∀ i ∈ ys, i ≤ 4) ∧
    (r%2=1 ∨ ∀ i ∈ ys, 0 < i → ys.count i%2=0) ∧
    checkCuts (Demand.palette 10 8 r) [a-3,b-2] xs ys (remain xs ys) B = true

private instance (r a b : ℕ) (raw : List ℕ) : Decidable (checked r a b raw) := by
  unfold checked
  infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem table : ∀ i : Fin 2, ∀ j k : Fin 3, ∀ s t u : Fin 4,
    let r := i.val+7
    let a := j.val+8
    let b := k.val+8
    let x := s.val+5
    let y := t.val+5
    let z := u.val+5
    Profile r a b x y z → checked r a b [8,8,8,8,x,y,z] := by decide +kernel

theorem signed_small_profile {r : ℕ} {μ : YoungDiagram}
    (eight : Cut.CyclicRegularLevel 8) (ru : r ≤ 8) (size : μ.card = 55+2*r)
    (R : Residual μ r) : Both (enlarged 10 (r/2) (1+r%2) (by decide) (by omega)) μ := by
  obtain ⟨a,b,x,y,z,cols,bp,au,zp,xu,K⟩ := small_profile ru size R
  let raw := [8,8,8,8,x,y,z]
  have rp := R.2.1
  have ⟨ab,_,yx,zy,_⟩ := K
  have C : checked r a b raw := by
    have T := table ⟨r-7,by omega⟩ ⟨a-8,by omega⟩ ⟨b-8,by omega⟩
      ⟨x-5,by omega⟩ ⟨y-5,by omega⟩ ⟨z-5,by omega⟩
    simp only [Nat.sub_add_cancel rp,Nat.sub_add_cancel (by omega : 8 ≤ a),Nat.sub_add_cancel bp,
      Nat.sub_add_cancel (by omega : 5 ≤ x),Nat.sub_add_cancel (by omega : 5 ≤ y),
      Nat.sub_add_cancel zp] at T
    exact T K
  obtain ⟨budget,pos,F,M,U,P,cuts⟩ := C
  apply ColumnLR.signed_short_columns μ (by decide : 10 ≤ 10) (by decide) (by decide)
    eight checkedShortArmSeeds [] raw (loads r) (by omega : 3 ≤ a) (by omega : 2 ≤ b) cols.symm
    (B:=31+r%2-deleted r raw) (by rw [staircase_card];exact budget)
    pos (load_sound F) M U _ (cuts_sound cuts)
  refine P.imp_right fun p i hi => ?_
  by_cases h : i ∈ loads r
  · exact p i h hi
  · rw [List.count_eq_zero.mpr h]

attribute [local irreducible] signedMultiplicity in
theorem ten_high_or_larger {n : ℕ} (hn : 65 ≤ n) (hm : parityIndex n = 10)
    (eight : Cut.CyclicRegularLevel 8)
    {μ : YoungDiagram} (t : Tableau n μ) (H : (2,0) ∈ μ) (N : (1,1) ∈ μ)
    (high : 2*parityIndex n+4 ≤ rowPrefix μ 4) :
    (∀ p, 0 < signedMultiplicity (largeTableau n hn) t p) ∨
      (9 ≤ armRadius n ∧ Residual μ (armRadius n)) := by
  obtain S|R := signed_or_residual hn hm eight checkedShortArmSeeds t H N high
  · exact Or.inl S
  by_cases big : 9 ≤ armRadius n
  · exact Or.inr ⟨big,R⟩
  have A := index_decomposition hn
  rw [hm] at A
  have size : μ.card = 55+2*armRadius n :=
    (show μ.card = n by simpa using (Fintype.card_congr t).symm).trans A
  have B := signed_small_profile eight (by omega) size R
  have E : largeDiagram n hn =
      enlarged 10 (armRadius n/2) (1+armRadius n%2) (by decide) (by omega) := by
    unfold largeDiagram
    congr 1
  rw [←E] at B
  exact Or.inl (fun p => (B p).2 _ _ t)

attribute [local irreducible] signedMultiplicity in
theorem ten_high_through_eight {n : ℕ} (hn : 65 ≤ n) (hm : parityIndex n = 10)
    (eight : Cut.CyclicRegularLevel 8) (small : armRadius n ≤ 8)
    (μ : YoungDiagram) (t : Tableau n μ) (H : (2,0) ∈ μ) (N : (1,1) ∈ μ)
    (high : 2*parityIndex n+4 ≤ rowPrefix μ 4) :
    ∀ p, 0 < signedMultiplicity (largeTableau n hn) t p :=
  (ten_high_or_larger hn hm eight t H N high).resolve_right (fun L => by
    have := L.1
    omega)

#print axioms signed_small_profile
#print axioms ten_high_or_larger
#print axioms ten_high_through_eight
end
end KiwiLean.S0047.TenWide
