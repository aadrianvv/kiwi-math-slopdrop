import KiwiLean.R412.SearchStaticGateTests
/-! All tests on a candidate axis are run and charged, including full
off-diagonal symmetry and every neighbouring-pair separation. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open ForestMeter
variable {X:Type} {n:ℕ}
structure AxisBud (a:AxisWire X n) (D:ℕ) (xs:List X) (M:ℕ) : Prop where
  ranks : n≤M
  scale : D≤M
  normal : a.norm≤M
  points : xs.length≤M
  rad : ∀x,(a.rad x).1.cap≤M ∧ (a.rad x).2≤M
  site : ∀j,(a.site j).2≤M
  pair : ∀x y,(a.pair x y).2≤M
private theorem siteRad_work (a:AxisWire X n) (D:ℕ) (xs:List X) (M:ℕ) (H:AxisBud a D xs M) (j:Fin (n+1)) :
    (siteRad a j).1.cap≤M ∧ (siteRad a j).2≤2*M+3 := by
  have P:=H.site j;have R:=H.rad (a.site j).1
  exact ⟨R.1,by change (a.site j).2+(a.rad (a.site j).1).2+3≤_;omega⟩
private theorem lift_work (q:Half×ℕ) (D t M:ℕ) (V:D≤M) (T:t≤128) (A:q.1.cap≤M) (C:q.2≤2*M+3) :
    (liftRad q t D).1.cap≤129*M ∧ (liftRad q t D).2≤600*(M+1)+30 := by
  have L:=shift_bounds q.1 (unaryMul D t).1
  have E:D*t≤M*128:=Nat.mul_le_mul V T
  have F:t*(2*D+4)≤128*(2*M+4):=Nat.mul_le_mul T (by omega)
  simp only [liftRad,(unaryMul_val ..).1,(unaryMul_val ..).2] at ⊢
  rw [(unaryMul_val ..).1] at L
  omega
private theorem test_work (a b:Half×ℕ) (M:ℕ) (A:a.1.cap≤129*M) (B:b.1.cap≤129*M)
    (C:a.2≤600*(M+1)+30) (D:b.2≤600*(M+1)+30) :
    (testLE a b).2≤3000*(M+1) := by
  have H:=halfLE_work _ _ _ A B
  change a.2+b.2+(halfLE a.1 b.1).2+3≤_;omega
private theorem graph_work (f:X→X→Check) (xs:List X) (M:ℕ) (H:∀x y,(f x y).2≤M) (m:xs.length≤M) :
    (graphQ f xs).2≤M*(M*(2*M+5)+3)+1+(M*(M+4)+1)+3 := by
  have S (x y:X) : (symmetricQ f x y).2≤2*M+3:=by have P:=H x y;have Q:=H y x;change _+_+3≤_;omega
  have A (x:X) : (allQ (symmetricQ f x) xs).2≤M*(2*M+5)+1 := (allQ_work _ _ (S x) xs).trans (by gcongr)
  have C:=(allQ_work _ _ A xs).trans (show xs.length*(M*(2*M+5)+1+2)+1≤M*(M*(2*M+5)+3)+1 from by gcongr)
  let loop:=fun x=>let a:=f x x;(!a.1,a.2+2)
  have E (x:X) : (loop x).2≤M+2:=Nat.add_le_add_right (H x x) 2
  have V:=(allQ_work loop _ E xs).trans (show xs.length*(M+2+2)+1≤M*(M+4)+1 from by gcongr)
  exact Nat.add_le_add_right (Nat.add_le_add C V) 3
def axisTicks (M:ℕ) :=
  let k:=3000*(M+1)
  8*(M+1)^2+(9*M+21)+(2*k+3)+2*(M*(2*k+5)+1)+(M*(k+2)+2)+
    (M*(M*(2*M+5)+3)+1+(M*(M+4)+1)+3)+30
theorem axisQ_work [DecidableEq X] (a:AxisWire X n) (D:ℕ) (xs:List X) (M:ℕ) (H:AxisBud a D xs M) :
    (axisQ a D xs).2≤axisTicks M := by
  let k:=3000*(M+1)
  have rad (x:X) : (a.rad x).1.cap≤129*M ∧ (a.rad x).2≤600*(M+1)+30:=by have P:=H.rad x;omega
  have sr (j:Fin (n+1)) : (siteRad a j).1.cap≤129*M ∧ (siteRad a j).2≤600*(M+1)+30:=by have P:=siteRad_work a D xs M H j;omega
  have lr (j:Fin (n+1)) (t:ℕ) (h:t≤128) : (liftRad (siteRad a j) t D).1.cap≤129*M ∧ (liftRad (siteRad a j) t D).2≤600*(M+1)+30 :=
    lift_work _ _ _ _ H.scale h (siteRad_work a D xs M H j).1 (siteRad_work a D xs M H j).2
  have Z:Half.zero.cap≤129*M:=by simp [Half.zero,Half.cap]
  have F:1≤600*(M+1)+30:=by omega
  have left (x:X) : (testLE (a.rad x) (Half.zero,1)).2≤k:=test_work _ _ _ (rad x).1 Z (rad x).2 F
  have right (x:X) : (testLE (Half.zero,1) (a.rad x)).2≤k:=test_work _ _ _ Z (rad x).1 F (rad x).2
  have box (x:X) : (boxQ a x).2≤2*k+3 := by
    have R:=right x;have C:=test_work _ _ _ (rad x).1 (rad a.right).1 (rad x).2 (rad a.right).2
    change (testLE _ _).2+(testLE _ _).2+3≤_;change _≤k at C;omega
  have mid (i:Fin n) : (middleQ a D i).2≤2*k+3 := by
    have U:=test_work _ _ _ (sr i.castSucc).1 (sr i.succ).1 (sr i.castSucc).2 (sr i.succ).2
    have L:=lr i.castSucc 128 le_rfl
    have V:=test_work _ _ _ (sr i.succ).1 L.1 (sr i.succ).2 L.2
    change (testLE _ _).2+(testLE _ _).2+3≤_;change _≤k at U V;omega
  have gap (i:Fin n) : (gapQ a D i).2≤k:=by
    have L:=lr i.castSucc 64 (by decide)
    exact test_work _ _ _ L.1 (sr i.succ).1 L.2 (sr i.succ).2
  have hxs:=H.points;have hn:=H.ranks;have t:=(physicalRange_cost n).trans (show 8*(n+1)^2≤8*(M+1)^2 from by gcongr)
  have x:=(allQ_work _ _ box xs).trans (show xs.length*(2*k+3+2)+1≤M*(2*k+5)+1 from by gcongr)
  have A:=allQ_work _ _ mid (physicalRange n).1;have B:=allQ_work _ _ gap (physicalRange n).1
  rw [physicalRange_val,List.length_finRange] at A B
  change (allQ (middleQ a D) (List.finRange n)).2≤n*(2*k+5)+1 at A
  have E:n*(2*k+5)≤M*(2*k+5):=Nat.mul_le_mul_right _ hn
  have F':n*(k+2)≤M*(k+2):=Nat.mul_le_mul_right _ hn
  have G:=graph_work a.pair xs M H.pair H.points
  have R:=left a.left;have L:=right a.left;have X0:=H.site 0;have Xn:=H.site (Fin.last n)
  have S:=H.scale;have U:=H.normal
  by_cases hn':n≤1 <;> simp only [axisQ,both,hn',ite_true,ite_false,axisTicks,physicalRange_val] <;> change _≤8*(M+1)^2+(9*M+21)+(2*k+3)+2*(M*(2*k+5)+1)+(M*(k+2)+2)+_+30 <;> omega
#print axioms axisQ_work
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter

