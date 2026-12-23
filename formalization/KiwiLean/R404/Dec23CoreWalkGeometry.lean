import KiwiLean.R404.Dec23ShieldExactWindows
import KiwiLean.R404.TriangularOrdinaryShieldRoot

/-! A true rectangular crossing visits both inner cores in the required open shield
bridge, and stays in the corresponding finite cylinder. This includes the origin join. -/
namespace KiwiLean.R404.Triangular.RecordCross
open Set MeasureTheory
open scoped ENNReal Classical
noncomputable section

def bridgeBox (l : ℕ) (a : ℤ) : Box :=
  ⟨a*(l:ℤ),-((l/4:ℕ):ℤ),8*l,2*(l/4),true⟩

private theorem second_coord (l : ℕ) (a : ℤ) {z : Site} (hz : z∈(bridgeBox l a).sites) :
    |z.2| ≤ ((l/4:ℕ):ℤ) := by
  obtain ⟨_,⟨lo,hi⟩⟩ := hz
  change -((l/4:ℕ):ℤ) ≤ z.2 at lo
  change z.2 ≤ -((l/4:ℕ):ℤ)+((2*(l/4):ℕ):ℤ) at hi
  push_cast at hi
  exact abs_le.mpr ⟨lo,by omega⟩

private theorem enters_core {u : ℤ} {l : ℕ} {z : Site} (hx : z.1=u)
    (hy : |z.2| ≤ ((l/4:ℕ):ℤ)) : z∈boxAround (u,0) (l/4) := by
  change max (z.1-u).natAbs (z.2-0).natAbs≤l/4
  rw [←Int.natCast_natAbs] at hy
  simpa [hx] using (show z.2.natAbs≤l/4 by exact_mod_cast hy)

private theorem bridge_inside (l : ℕ) (a : ℤ) :
    (bridgeBox l a).sites ⊆ shieldWindow l (a-2) (a+10) (-2) 2 := by
  rintro z ⟨⟨lo,hi⟩,⟨ly,uy⟩⟩
  change a*(l:ℤ)≤z.1 at lo
  change z.1≤a*(l:ℤ)+((8*l:ℕ):ℤ) at hi
  change -((l/4:ℕ):ℤ)≤z.2 at ly
  change z.2≤ -((l/4:ℕ):ℤ)+((2*(l/4):ℕ):ℤ) at uy
  have hd : ((l/4:ℕ):ℤ)≤(l:ℤ) := by exact_mod_cast Nat.div_le_self l 4
  change (a-2)*(l:ℤ) ≤ z.1 ∧ z.1 ≤ (a+10)*(l:ℤ) ∧ -2*(l:ℤ) ≤ z.2 ∧ z.2 ≤ 2*(l:ℤ)
  push_cast at hi uy
  simp only [sub_mul,add_mul]
  omega

private theorem contains_bridge {l : ℕ} {a : ℤ} {S : Set Site} {ω : Config}
    (ins : shieldWindow l (a-2) (a+10) (-2) 2 ⊆ S) (H : ω ∈ (bridgeBox l a).cross true) :
    ∃ x ∈ boxAround (a*(l:ℤ),0) (l/4), ∃ y ∈ boxAround ((a+8)*(l:ℤ),0) (l/4),
      Walk (openSites ω ∩ S) x y := by
  obtain ⟨x,hx,y,hy,hw⟩ := H
  change x.1=a*(l:ℤ) at hx
  change y.1=a*(l:ℤ)+((8*l:ℕ):ℤ) at hy
  have he : y.1 = (a+8)*(l:ℤ) := by push_cast at hy; rw [add_mul]; exact hy
  have lifting : {z | ω z=true} ∩ (bridgeBox l a).sites ⊆ openSites ω ∩ S := by
    rintro z ⟨red,inside⟩
    exact ⟨red,ins (bridge_inside l a inside)⟩
  exact ⟨x,enters_core hx (second_coord l a hw.1.2),y,
    enters_core he (second_coord l a hw.target_mem.2),
    hw.mono lifting⟩

theorem open_bridge_coverage (l : ℕ) (i : ShieldOpenIndex) (hi : i.1≠0) :
    (bridgeBox l (8*i.2)).cross true ⊆ (literalShieldBridgeTest l i).event := by
  intro ω H
  have eq : (↑(literalShieldBridgeTest l i).sites:Set Site)=shieldOpenWindow l i := Set.Finite.coe_toFinset _
  have ins : shieldWindow l (8*i.2-2) (8*i.2+10) (-2) 2 ⊆ ↑(literalShieldBridgeTest l i).sites := by
    rw [eq,shieldOpenWindow,ite_eq_right hi]
  obtain ⟨x,hx,y,hy,hw⟩ := contains_bridge ins H
  have he : (8*i.2+8)*(l:ℤ) = 8*(i.2+1)*(l:ℤ) := by ring
  rw [he] at hy
  exact ⟨x,hx,y,hy,hw⟩

theorem root_bridge_coverage (l : ℕ) :
    (bridgeBox l 0).cross true ⊆ (literalRootBridgeTest l).event := by
  intro ω H
  have eq : (↑(literalRootBridgeTest l).sites:Set Site)=shieldRootWindow l := Set.Finite.coe_toFinset _
  have ins : shieldWindow l (0-2) (0+10) (-2) 2 ⊆ ↑(literalRootBridgeTest l).sites := by
    rw [eq]; exact Subset.rfl
  obtain ⟨x,hx,y,hy,hw⟩ := contains_bridge ins H
  have x0 : x ∈ boxAround ((0:ℤ),0) (l/4) := by simpa only [zero_mul] using hx
  exact ⟨x,x0,y,by simpa [shieldCenter] using hy,hw⟩

#print axioms open_bridge_coverage
#print axioms root_bridge_coverage
end
end KiwiLean.R404.Triangular.RecordCross
