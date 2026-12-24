import KiwiLean.R007.RawPacketEnvelope
/-! For every test between two compact caps only one scalar from each cap
leaves it. The identity is an equality of genuine white-noise directions. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set MeasureTheory Real
open scoped ENNReal RealInnerProductSpace

theorem packet_adjacent_split {a b c:ℝ} (ab:a≤b) (bc:b≤c) (t:ℝ):
    packetLoad a c t=packetLoad a b t+packetLoad b c t := by
  apply Lp.ext
  filter_upwards [localLoad_ae (Ioc a c) measurableSet_Ioc t,localLoad_ae (Ioc a b) measurableSet_Ioc t,
    localLoad_ae (Ioc b c) measurableSet_Ioc t,Lp.coeFn_add (packetLoad a b t) (packetLoad b c t)] with x w l r s
  rw [s]
  change localLoad (Ioc a c) _ _ x=localLoad (Ioc a b) _ _ x+localLoad (Ioc b c) _ _ x
  rw [w,l,r]
  by_cases hx:x∈Ioc a c
  · rcases le_or_gt x b with k|k
    · have h:x∈Ioc a b:=⟨hx.1,k⟩
      have g:x∉Ioc b c:=fun z=>k.not_gt z.1
      simp [hx,h,g]
    · have h:x∉Ioc a b:=fun z=>k.not_ge z.2
      have g:x∈Ioc b c:=⟨k,hx.2⟩
      simp [hx,h,g]
  · have h:x∉Ioc a b:=fun z=>hx ⟨z.1,z.2.trans bc⟩
    have g:x∉Ioc b c:=fun z=>hx ⟨ab.trans_lt z.1,z.2⟩
    simp [hx,h,g]

theorem two_cap_center_split {r t T:ℝ} (hr:0≤r) (left:r≤t) (right:t≤T-r):
    interior T t=exp (-(t-r)/2) • packetLoad 0 r r+
      exp (-((T-r)-t)/2) • packetLoad (T-r) T (T-r)+packetLoad r (T-r) t := by
  change packetLoad 0 T t=_
  have h:r≤T-r:=left.trans right
  have b:T-r≤T:=sub_le_self _ hr
  rw [packet_adjacent_split hr (h.trans b) t,packet_adjacent_split h b t,
    packet_to_right left 0,packet_to_left right T]
  abel
#print axioms packet_adjacent_split
#print axioms two_cap_center_split
end KiwiLean.R007.Gaussian
