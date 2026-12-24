import KiwiLean.R404.Dec23GPSHausdorffPorts
import KiwiLean.R404.Dec23GPSClusterWireScore

/-! The literal finite Hausdorff bag of all unmodified critical components
of a specified lattice diameter in a finite frame. Its wire scores squeeze
each genuine same-cluster port incidence with a single mesh error. No
label matching, enumeration order, independent mark law, or continuum
marginal convergence is included in the definition. -/
noncomputable section
open Real Set Filter Metric TopologicalSpace
open scoped Topology Classical
namespace KiwiLean.R404.Triangular.GPSNetwork
open GPSWire

def largeSeed (U:Set Site) (h:ℕ) (x:Site):Prop :=
  x∈U ∧ ∃v∈baseComponent U x,∃w∈baseComponent U x,h≤latticeDist v w

def seedPiece (R:ℝ) (U:Set Site) (fu:U.Finite) (h:ℕ) (x:{z:Site//largeSeed U h z}) :
    Piece (ℝ×ℝ) :=
  let K:=baseComponent U x.val
  let fK:K.Finite:=fu.subset (fun _ hz=>(show Walk U x.val _ from hz).target_mem)
  ⟨⟨axialMesh R '' K,(fK.image _).isCompact⟩,
    ⟨axialMesh R x.val,x.val,Walk.refl x.prop.1,rfl⟩⟩

def meshBag (R:ℝ) (U:Set Site) (fu:U.Finite) (h:ℕ):Ensemble (ℝ×ℝ) := by
  let G:={z:Site | largeSeed U h z}
  have fg:G.Finite:=fu.subset (fun _ hz=>hz.1)
  letI : Fintype {z:Site//largeSeed U h z}:=fg.fintype
  exact ⟨Set.range (seedPiece R U fu h),(Set.finite_range (seedPiece R U fu h)).isCompact⟩

theorem mem_meshBag {R:ℝ} {U:Set Site} {fu:U.Finite} {h:ℕ} (K:Piece (ℝ×ℝ)) :
    K∈meshBag R U fu h ↔ ∃x:{z:Site//largeSeed U h z},seedPiece R U fu h x=K := Iff.rfl

def portData (R:ℝ) (U:Set Site) (fu:U.Finite) (h:ℕ) (i j:Site):Data (ℝ×ℝ):=
  ((axialMesh R i,axialMesh R j),meshBag R U fu h)

theorem true_cluster_wire {R:ℝ} (rp:0<R) (U:Set Site) (fu:U.Finite) (h r:ℕ)
    (i j:Site) (A B:Set Site) (ai:boxAround i r⊆A) (ao:A⊆collar (boxAround i r))
    (bi:boxAround j r⊆B) (bo:B⊆collar (boxAround j r)) (L:ℝ) (guard:(r:ℝ)/R≤L):
    (score L (portData R U fu h i j)<(r:ℝ)/R → longHit U h A B) ∧
    (longHit U h A B → score L (portData R U fu h i j)≤(r:ℝ)/R+1/R) := by
  let P:=portData R U fu h i j
  have hits (x:{z:Site//largeSeed U h z}) (k:Site) (D:Set Site) (ins:boxAround k r⊆D)
      (out:D⊆collar (boxAround k r)) :=
    site_incidence_bounds rp k r (baseComponent U x.val) D ins out (seedPiece R U fu h x) rfl
  constructor
  · intro yes
    obtain ⟨S,hs,a,b⟩:=(score_lt_iff L ((r:ℝ)/R) guard P).mp yes
    obtain ⟨x,rfl⟩:=(mem_meshBag S).mp hs
    obtain ⟨u,ux,ua⟩:=(hits x i A ai ao).1 a
    obtain ⟨v,vx,vb⟩:=(hits x j B bi bo).1 b
    exact ⟨x.val,⟨u,ua,ux⟩,⟨v,vb,vx⟩,x.prop.2⟩
  · rintro ⟨x,⟨a,ma,wa⟩,⟨b,mb,wb⟩,diam⟩
    let y:{z:Site//largeSeed U h z}:=⟨x,(show Walk U x a from wa).1,diam⟩
    let S:=seedPiece R U fu h y
    have H:=score_le_cost L P S ((mem_meshBag S).mpr ⟨y,rfl⟩)
    exact H.trans (max_le ((hits y i A ai ao).2 ⟨a,wa,ma⟩) ((hits y j B bi bo).2 ⟨b,wb,mb⟩))

/-- Moving centers may depend on the entire critical coloring. Only joint
unmarked Hausdorff convergence is used; the single selected level must be
regular for the resulting scalar score. -/
theorem physical_cluster_wire_limit {J:Type*} {l:Filter J} {R:J→ℝ} {U:J→Set Site}
    (fu:∀n,(U n).Finite) (h r:J→ℕ) (i j:J→Site) (A B:J→Set Site)
    {p:Data (ℝ×ℝ)} (matchE:Tendsto (fun n=>portData (R n) (U n) (fu n) (h n) (i n) (j n)) l (𝓝 p))
    (L ρ:ℝ) (limGuard:ρ≤L) (regular:score L p≠ρ) (pos:∀ᶠ n in l,0<R n)
    (width:Tendsto (fun n=>(r n:ℝ)/R n) l (𝓝 ρ)) (mesh:Tendsto (fun n=>1/R n) l (𝓝 0))
    (guard:∀ᶠ n in l,(r n:ℝ)/R n≤L)
    (ports:∀ᶠ n in l,boxAround (i n) (r n)⊆A n ∧ A n ⊆ collar (boxAround (i n) (r n)) ∧
        boxAround (j n) (r n)⊆B n ∧ B n ⊆ collar (boxAround (j n) (r n))) :
    ∀ᶠ n in l,longHit (U n) (h n) (A n) (B n) ↔
      ∃S∈p.2,(∃u∈S,dist p.1.1 u<ρ) ∧ (∃v∈S,dist p.1.2 v<ρ) := by
  apply wire_event_stable matchE L ρ limGuard regular _ width
      (show Tendsto (fun n=>(r n:ℝ)/R n+1/R n) l (𝓝 ρ) by simpa only [add_zero] using width.add mesh)
  filter_upwards [pos,ports,guard] with n rp P g
  exact true_cluster_wire rp _ (fu n) _ _ _ _ _ _ P.1 P.2.1 P.2.2.1 P.2.2.2 _ g

#print axioms true_cluster_wire
#print axioms physical_cluster_wire_limit
end KiwiLean.R404.Triangular.GPSNetwork
