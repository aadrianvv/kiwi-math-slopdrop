import KiwiLean.R412.SearchMetadataImageAllowance
set_option autoImplicit false
set_option synthInstance.maxSize 6144
set_option maxHeartbeats 100000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive Markers Stretch.Cone.Run Stretch Spread ForestMeter SparseMeter BitWork
variable {h k:ℕ} (a:PriceCase h k)
private theorem imageTally
    (pt ed ra lb co vi bank rails dd rg th gu bo la m sc se sw b d de no ma lv ac desk st extra:ℕ)
    (Q:desk=bank+lb+dd+rg+extra+12) :
    pt+ed+ra+lb+co+bank+rails+dd+rg+th+gu+bo+la+m+sc+se+(1+sw+4)+b+d+de+no+ma+lv+ac+35≤
      (pt+ed+ra+lb+co+vi+desk+st+m+ac+se+sc)+desk+sw+
        (rails+th+gu+bo+la+b+d+de+no+ma+lv+40):=by omega
attribute [local irreducible] Shape.PreparedRow.groundCache Shape.PreparedRow.produceColumns Shape.PreparedRow.produceRows
  scaleBank baseSeeds fromTreePayload buildAxisRows naturalWire massWire unaryMul
variable {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E} (p:Placement H a.z.2.key) (scr:a.z.2.key.Script)
theorem image_priced : (a.currentImage p scr).2≤a.snapshotAllowance := by
  have T:=snapshot_labels a.rows a.o a.z a.w a.t a.base a.colour a.d a.caps p scr a.hits a.G a.graph a.conn a.two a.trees
  have U:a.buildLabels.1.active=a.p.labels:=T.1.trans a.truePorts.labels.symm
  let fresh:=baseSeeds h a.z.2.key.level.val a.m a.z.1.val a.buildLabels.1.active.length
  have F:fresh=a.denSeeds:=by dsimp only [fresh,denSeeds];rw [U]
  let seed:=wrapNatural (fresh.1.K,1)
  have S:seed.2=1+a.denSeeds.1.K.length+4:=by change 1+fresh.1.K.length+4=_;rw [F]
  let staging:=a.desk.1.kept a.w
  have K:a.desk.2=a.bank.fee+a.cache.labels.2+a.buildingDD.2+a.buildingRange.2+a.buildingDD.1*21+12:=rfl
  change a.cache.points.2+a.cache.edges.2+a.cache.rays.2+a.cache.labels.2+a.col.seq.2+a.bank.fee+a.savedRails.2+
    a.buildingDD.2+a.buildingRange.2+a.buildingThreshold.2+a.frozenGuard.2+a.frozenBoard.2+a.buildLabels.2+
    a.m+a.scales.2+fresh.2+seed.2+(naturalWire (directions h)).2+(naturalWire a.buildingDD.1).2+
    (naturalWire (extent h)).2+(naturalWire (1000000*extent h)).2+(massWire a.m).2+a.q.levels.2+
      a.buildLabels.1.active.length+35≤_
  rw [S,F,U];unfold snapshotAllowance extras
  exact imageTally _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K
theorem all_images_priced (h k:ℕ) : ∃j,∀ (a:PriceCase h k) {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    (p:Placement H a.z.2.key) (scr:a.z.2.key.Script), (a.currentImage p scr).2≤(a.n+2)^j := by
  obtain ⟨j,J⟩:=@growsImage h k
  exact ⟨j,fun a _ _ _ _ _ p scr=>(a.image_priced p scr).trans (J a)⟩
#print axioms image_priced
#print axioms all_images_priced
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
