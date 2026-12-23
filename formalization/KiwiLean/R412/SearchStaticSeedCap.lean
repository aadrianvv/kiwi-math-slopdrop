import KiwiLean.R412.SearchStaticNameCounts
set_option autoImplicit false
set_option maxHeartbeats 270000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Spread Stretch.Cone.Run ForestMeter
variable {h n:ℕ}
private theorem count_charge {x M g G l L t q : ℕ} (size:x≤M) (fee:g≤G) (lev:l+t≤L) (Q:q=1+x*(2*x+4)) :
    x*x+(q+g+x+4)+(l+1)+(t+g+x+5)≤M*M+(1+M*(2*M+4)+G+M+4)+(L+1)+(L+G+M+5) := by
  have P:=Nat.mul_le_mul size size
  have F:=Nat.mul_le_mul size (Nat.add_le_add_right (Nat.mul_le_mul_left 2 size) 4)
  omega
private theorem last_sum (b:ℕ) : ∃a,∀x:ℕ,(lastAt b x).1+(lastAt b x).2≤(x+2)^a := by
  let f:UCalc ℕ:=copyU id
  have K:Metered id (scaleLast b f):=last_ok (copyU_ok (VisitGrowth.self id)) b
  exact K.1.add K.2
theorem countSeedCaps (h:ℕ) : ∃k,∀ (n:ℕ) (b:Shape h),
    let s:=cardinalSeeds b n
    s.1.1+s.1.2+s.2.1+s.2.2≤(n+2)^k := by
  let u:=Growing.source (id:ℕ→ℕ);let c:=fun t:ℕ=>Growing.constant (s:=(id:ℕ→ℕ)) t
  let m:=u+c (4*h)
  obtain ⟨a,A⟩:=last_sum (directions h)
  let h0:=(m+2+16)^12
  let result:=m*m+(1+m*(2*m+4)+h0+m+4)+((m+2)^a+1)+((m+2)^a+h0+m+5)
  obtain ⟨k,B⟩:=result.bound;refine ⟨k,?_⟩;intro n b
  let M:=n+4*h;let z:=groundPoints b (M+2) (n,n+1) rfl
  have E:(b.points (List.finRange n)).length=Fintype.card (b.Points (X:=Fin n)):=
    listing_size _ (b.points_complete List.mem_finRange) (points_unique b _ (List.nodup_finRange n))
  have U:Fintype.card (b.Points (X:=Fin n))≤M:=by simpa only [Fintype.card_fin] using augmented_size b (Fin n)
  have size:z.1.length≤M:=by rw [show z.1=b.points (List.finRange n) from groundPoints_val ..,E];exact U
  have nodes:(Executable.rawNodes b).length≤M+2:=by
    simp only [Shape.points,List.length_append,List.length_map,List.length_finRange] at E;omega
  have C:=groundPoints_load b (M+2) (n,n+1) rfl (by dsimp [M];omega) (by change n+1≤_;dsimp [M];omega) nodes
  have gz:z.2≤h0.read n:=(Nat.le_add_left ..).trans C
  have L:(lastAt (directions h) z.1.length).1+(lastAt (directions h) z.1.length).2≤(M+2)^a:=
    (A z.1.length).trans (Nat.pow_le_pow_left (Nat.add_le_add_right size 2) a)
  change (unaryMul z.1.length z.1.length).1+((unaryMul z.1.length z.1.length).2+z.2+z.1.length+4)+
    ((lastAt (directions h) z.1.length).1+1)+((lastAt (directions h) z.1.length).2+z.2+z.1.length+5)≤_
  rw [(unaryMul_val ..).1]
  exact (count_charge size gz L (unaryMul_val _ _).2).trans (B n)
#print axioms countSeedCaps
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
