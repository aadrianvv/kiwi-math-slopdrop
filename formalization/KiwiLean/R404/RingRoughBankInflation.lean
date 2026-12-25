import KiwiLean.R398.CardyMidpoints
import KiwiLean.R404.RingClosedBankTiles
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel
open Set Real Cardy Boundary KiwiLean.R404.Triangular
theorem tile_block_inflates {V:Set Site} (D:Pointed V) {ε a b l r:ℝ} (mesh:D.Mesh ε) (pos:0<ε)
    (lo:0≤l) (hi:r≤2*π) (start:l+8*ε<a) (stop:b<r-8*ε):
    D.arcTiles a b⊆SC.tilesOn D (Icc l r):=by
  rintro x ⟨vx,t,ht,hx⟩
  obtain ⟨y,e,mem⟩:=D.tile_bank_inside mesh pos lo hi vx ⟨start.trans_le ht.1,ht.2.trans_lt stop⟩ hx
  exact ⟨y,e,D.offset (middle x y),Ioo_subset_Icc_self mem,D.edge_offset e.mem⟩
#print axioms tile_block_inflates

end KiwiLean.R398.Arm.Transform.Stop.Peel

