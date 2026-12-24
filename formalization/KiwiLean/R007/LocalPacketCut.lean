import KiwiLean.R007.RawPacketEnvelope
import KiwiLean.R007.WhiteCutSupport
/-! Actual independent interval and complement coordinates in finite noise;
the two exported coordinates suffice for an arbitrary change of that entire
interval as seen by all exterior tests. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set MeasureTheory Real
open scoped ENNReal RealInnerProductSpace
def outsidePacket (T a b t:ℝ):Driving:=localLoad (Ioc 0 T \ Ioc a b) (measurableSet_Ioc.diff measurableSet_Ioc) t

theorem finite_packet_split {a b T:ℝ} (ha:0≤a) (hb:b≤T) (t:ℝ):
    interior T t=packetLoad a b t+outsidePacket T a b t := by
  apply Lp.ext
  filter_upwards [localLoad_ae (Ioc 0 T) measurableSet_Ioc t,localLoad_ae (Ioc a b) measurableSet_Ioc t,
    localLoad_ae (Ioc 0 T \ Ioc a b) (measurableSet_Ioc.diff measurableSet_Ioc) t,
    Lp.coeFn_add (packetLoad a b t) (outsidePacket T a b t)] with x w l r s
  rw [s]
  change localLoad (Ioc 0 T) _ _ x=localLoad (Ioc a b) _ _ x+localLoad (Ioc 0 T \ Ioc a b) _ _ x
  rw [w,l,r]
  by_cases h : x∈Ioc a b
  · have g:x∈Ioc 0 T:=⟨ha.trans_lt h.1,h.2.trans hb⟩
    simp [h,g]
  · by_cases g:x∈Ioc 0 T <;> simp [h,g]

theorem packet_outside_orthogonal {S:Type} {A:S→Driving} {a b:ℝ}
    (sa:∀i,sheetSupported (Ioc a b) (A i)) (T:ℝ) (i:S) (u:ℝ):
    ⟪A i,outsidePacket T a b u⟫=0 := by
  exact disjoint_sheet_inner (sa i) (restricted_support _ (measurableSet_Ioc.diff measurableSet_Ioc) _)
    (Set.disjoint_left.mpr fun _ h g=>g.2 h)
#print axioms finite_packet_split
#print axioms packet_outside_orthogonal
end KiwiLean.R007.Gaussian
