import KiwiLean.S0047.EnlargedTenDepthThreeActual
import KiwiLean.S0047.EnlargedTenLastRowCuts
import KiwiLean.S0047.EnlargedShortOptimal

/-! Complete signed support in every depth-three corner at index ten.
Only depth-two corners at radii eleven through seventeen remain. -/
namespace KiwiLean.S0047.TenWide
noncomputable section
open OAI.Saxl Adaptive Marked YoungDiagram ShortTail TwelveResidual Shape Shape.ArmPacket Third

set_option maxHeartbeats 600000 in
theorem Third.last_signed {μ : YoungDiagram} {r : ℕ} (rp : 16 ≤ r) (ru : r ≤ 17)
    (size : μ.card = 55+2*r) (low : rowPrefix μ 2 ≤ 18)
    (vl : 7 ≤ μ.rowLen 4) (height : 9 ≤ μ.colLen 3) :
    Both (enlarged 10 (r/2) (1+r%2) (by decide) (by omega)) μ := by
  obtain ⟨f,b,c,q,v,x,y,z,w,l,rows,fb,bf,cb,qc,vq,V,xv,yx,zy,wz,wp,mass,cap⟩ :=
    leading size low vl height
  cases l with
  | nil => simp only [List.sum_nil] at mass;omega
  | cons h l =>
    have hp := μ.pos_of_mem_rowLens h (by rw [rows];simp)
    have hw := cap h (by simp)
    have ord := μ.rowLens_sorted.pairwise
    rw [rows] at ord
    have tail : ∀ i ∈ l, i ≤ h :=
      (List.pairwise_cons.mp ord.of_cons.of_cons.of_cons.of_cons.of_cons.of_cons.of_cons.of_cons.of_cons).1
    obtain ⟨W,A,B,M,P⟩ := last_bounds rp ru hp
    obtain ⟨F,R⟩ := zero_tail l
    let ys := [4,4,4,penultimate r h,lastLoad r h] ++ List.replicate l.length 0
    refine signed_row_cuts (ys:=ys) size rows (by omega) (by omega) ?_ ?_ ?_ ?_ ?_
    · exact .cons (by omega) (.cons (by omega) (.cons (by omega) (.cons (by omega) (.cons (by omega) F))))
    · simp [ys];omega
    · intro i hi
      simp only [ys,List.mem_append,List.mem_cons,List.mem_nil_iff,or_false] at hi
      rcases hi with (rfl|rfl|rfl|rfl|rfl)|h <;> try first | assumption | decide
      have := List.eq_of_mem_replicate h
      omega
    · refine P.imp_right fun p j jp ju => ?_
      simpa only [ys,List.count_append,List.count_replicate,beq_iff_eq,
        show 0 ≠ j by omega,ite_false,Nat.add_zero] using p j jp ju
    · dsimp only [ys,List.cons_append,List.nil_append,remain]
      rw [R]
      simp only [List.sum_cons] at mass
      exact last_cuts l rp ru fb bf cb qc vq V xv yx zy wz wp hw hp (by omega) tail

def Second (μ : YoungDiagram) (r : ℕ) : Prop :=
  Corner μ r ∧ 11 ≤ r ∧ 19 ≤ rowPrefix μ 2 ∧ rowPrefix μ.transpose 5 ≤ 2*r+13 ∧
  6 ≤ μ.colLen 5 ∧ μ.colLen 5 ≤ 9 ∧ (rowPrefix μ 2 ≤ 23 → 7 ≤ μ.colLen 5) ∧
  roomAt 2 ((List.range 5).map μ.colLen) < r

theorem third_or_second {μ : YoungDiagram} {r : ℕ} (ru : r ≤ 17)
    (size : μ.card = 55+2*r) (L : Larger μ r) :
    Both (enlarged 10 (r/2) (1+r%2) (by decide) (by omega)) μ ∨ Second μ r := by
  obtain ⟨⟨C,_,_,cases⟩,rp,T⟩ := L
  rcases cases with ⟨_,X,P,A,B,D⟩|⟨X,_,P,A,_,V,_⟩
  · obtain ⟨_,eleven,lack⟩|⟨low,_⟩ := T
    · exact Or.inr ⟨C,eleven,X,P,A,B,D,lack⟩
    · omega
  left
  by_cases height : 9 ≤ μ.colLen 3
  · by_cases small : r ≤ 15
    · exact Third.signed rp small size X V height
    exact Third.last_signed (by omega) ru size X V height
  obtain ⟨high,_⟩|⟨_,E,_⟩ := T
  · omega
  exact even_rows rp ru (by omega) size X P (by omega)

attribute [local irreducible] signedMultiplicity in
theorem ten_signed_or_second {n : ℕ} (hn : 65 ≤ n) (hm : parityIndex n = 10)
    {μ : YoungDiagram} (t : Tableau n μ) (H : (2,0) ∈ μ) (N : (1,1) ∈ μ)
    (high : 2*parityIndex n+4 ≤ rowPrefix μ 4) :
    (∀ p, 0 < signedMultiplicity (largeTableau n hn) t p) ∨ Second μ (armRadius n) := by
  obtain S|L := ten_signed_or_larger hn hm t H N high
  · exact Or.inl S
  have W := (index_radius_window hn).2 (by rw [hm])
  have A := index_decomposition hn
  rw [hm] at W A
  have size : μ.card = 55+2*armRadius n :=
    (show μ.card = n by simpa using (Fintype.card_congr t).symm).trans A
  obtain B|D := third_or_second (by omega) size L
  · have E : largeDiagram n hn =
        enlarged 10 (armRadius n/2) (1+armRadius n%2) (by decide) (by omega) := by
      unfold largeDiagram
      congr 1
    rw [←E] at B
    exact Or.inl (fun p => (B p).2 _ _ t)
  exact Or.inr D

theorem optimal_through_ten {n : ℕ} (hn : 65 ≤ n) (hm : parityIndex n = 10)
    (small : armRadius n ≤ 10) : OptimalSplitSource (largeTableau n hn) := by
  apply optimal_of_high_nonhooks n hn
  intro μ t H N high
  exact (ten_signed_or_second hn hm t H N high).resolve_right (fun L => by
    have := L.2.1
    omega)

#print axioms third_or_second
#print axioms ten_signed_or_second
#print axioms optimal_through_ten
end
end KiwiLean.S0047.TenWide
