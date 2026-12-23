import KiwiLean.R412.SearchMetadataFreezeGrowth
import KiwiLean.R412.SearchMetadataSnapshotValues
import KiwiLean.R412.SearchStaticWordBudgets
/-! Price the one-time physical image. Shared source forest, chart scale
seeds and sparse alphabet are paid on this row as well. The bound is
independent of which fixed placement/script and of every trial's output. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive Markers Stretch.Cone.Run Stretch Spread ForestMeter SparseMeter BitWork
variable {h k:ℕ} (a:PriceCase h k)
abbrev bank := fromTreePayload a.rows a.o a.z a.hits (Executable.stock h).shape.length a.d
abbrev extras :=
  a.savedRails.2+a.buildingThreshold.2+a.frozenGuard.2+a.frozenBoard.2+a.buildLabels.2+
    (naturalWire (directions h)).2+(naturalWire a.buildingDD.1).2+(naturalWire (extent h)).2+
    (naturalWire (1000000*extent h)).2+(massWire a.m).2+a.q.levels.2+40
theorem growExtras : Grow (fun a:PriceCase h k=>a.extras) := by
  have B:=@growsRailBuild h k;have T:=(@growsThreshold h k).2;have Q:=(@growsFrozenChart h k).1
  have R:=(@growsFrozenChart h k).2;have L:=@growsLabelBuild h k;have M:=@growM h k
  have D:Grow (fun a:PriceCase h k=>a.buildingDD.1):=growInput.mono fun a=>a.trueCap.step
  have V:Grow (fun a:PriceCase h k=>naturalWireBill a.buildingDD.1):=by simp only [Grow,naturalWireBill];meter_poly
  have W:Grow (fun a:PriceCase h k=>(naturalWire a.buildingDD.1).2):=V.mono (fun a=>(naturalWire_spec _).2.2.2)
  have Mass:Grow (fun a:PriceCase h k=>(1+a.m*(2*a.m+4))+naturalWireBill (a.m*a.m)+3):=by
    simp only [Grow,naturalWireBill];meter_poly
  have MM:Grow (fun a:PriceCase h k=>(massWire a.m).2):=Mass.mono (fun a=>(massWire_spec _ ((by decide : 0<2).trans_le (a.two.trans a.sizes.1))).2.2.2)
  have levels:Grow (fun a:PriceCase h k=>a.q.levels.2):=growD.mono (fun a=>a.caps.level.2)
  simp only [Grow,extras];meter_poly
def snapshotAllowance (a:PriceCase h k):=a.charge.2+a.desk.2+a.denSeeds.1.K.length+a.extras
theorem growsImage : Grow (fun a:PriceCase h k=>a.snapshotAllowance) := by
  have W:=@all_word_work h k;have D:=@growFullDesk h k;have F:Grow (fun a:PriceCase h k=>a.denSeeds.1.K.length):=growSeeds.mono (fun _=>by omega)
  have E:=@growExtras h k;simp only [Grow,snapshotAllowance];meter_poly
variable {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E} (p:Placement H a.z.2.key) (scr:a.z.2.key.Script)
abbrev currentImage:=snapshot a.rows a.o a.z a.w a.t a.base a.colour a.d a.caps p scr a.hits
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
  change _ ≤ (2*(a.cache.points.2+a.cache.edges.2+a.cache.rays.2+a.cache.labels.2+a.col.seq.2+a.visits.seq.2+
    a.desk.2+staging.2+a.m+a.p.labels.length+a.denSeeds.2+a.scales.2)+a.emittedTable.2+16)+a.desk.2+
      a.denSeeds.1.K.length+_
  omega
theorem all_images_priced (h k:ℕ) : ∃j,∀ (a:PriceCase h k) {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    (p:Placement H a.z.2.key) (scr:a.z.2.key.Script), (a.currentImage p scr).2≤(a.n+2)^j := by
  obtain ⟨j,J⟩:=@growsImage h k
  exact ⟨j,fun a _ _ _ _ _ p scr=>(a.image_priced p scr).trans (J a)⟩
#print axioms image_priced
#print axioms all_images_priced
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
