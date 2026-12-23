import KiwiLean.R404.Dec23GPSPhysicalClusterBag

/-! Simultaneous convergence of every graph edge, every boundary attachment,
and hence *every enabled-mark read* on the same mesoscopic network. Both
terminals can be arbitrary finite unions of small marked or deterministic
balls; no one-cluster matching or independent limiting edges are assumed. -/
noncomputable section
open Real Set Function Filter Metric TopologicalSpace
open scoped Topology Classical
namespace KiwiLean.R404.Triangular.GPSNetwork
open GPSWire

def portsUnion {P:Type*} (p:Finset P) (D:P→Set Site):Set Site:={x|∃k∈p,x∈D k}

def pairTable {P I:Type*} (port:I→P) (L Z:Finset P) (wire:P→P→Prop) : Net I where
  direct:=decide (∃a∈L,∃b∈Z,wire a b)
  start i:=decide (∃a∈L,wire a (port i))
  stop i:=decide (∃b∈Z,wire (port i) b)
  edge i j:=decide (i≠j ∧ wire (port i) (port j))

private theorem union_left {P:Type*} (L:Finset P) (D:P→Set Site) (B U:Set Site) (h:ℕ):
    longHit U h (portsUnion L D) B ↔ ∃p∈L,longHit U h (D p) B:=by
  constructor
  · rintro ⟨x,⟨a,⟨p,hp,atP⟩,walk⟩,right,diam⟩;exact ⟨p,hp,x,⟨a,atP,walk⟩,right,diam⟩
  · rintro ⟨p,hp,x,⟨a,atP,walk⟩,right,diam⟩;exact ⟨x,⟨a,⟨p,hp,atP⟩,walk⟩,right,diam⟩

private theorem union_right {P:Type*} (Z:Finset P) (D:P→Set Site) (A U:Set Site) (h:ℕ):
    longHit U h A (portsUnion Z D) ↔ ∃p∈Z,longHit U h A (D p):=by
  constructor
  · rintro ⟨x,left,⟨b,⟨p,hp,atP⟩,walk⟩,diam⟩;exact ⟨p,hp,x,left,⟨b,atP,walk⟩,diam⟩
  · rintro ⟨p,hp,x,left,⟨b,atP,walk⟩,diam⟩;exact ⟨x,left,⟨b,⟨p,hp,atP⟩,walk⟩,diam⟩

theorem literal_pair_table {P I:Type*} (port:I→P) (L Z:Finset P) (B:I→Set Site) (D:P→Set Site)
    (ports:∀i,D (port i)=collar (B i)) (U:Set Site) (h:ℕ):
    macroPortNet B U (portsUnion L D) (portsUnion Z D) h =
      pairTable port L Z (fun p q=>longHit U h (D p) (D q)):=by
  have start (i:I):longHit U h (portsUnion L D) (collar (B i)) ↔ ∃a∈L,longHit U h (D a) (D (port i)):=by
    rw [←ports i];exact union_left L D _ U h
  have stop (i:I):longHit U h (collar (B i)) (portsUnion Z D) ↔ ∃b∈Z,longHit U h (D (port i)) (D b):=by
    rw [←ports i];exact union_right Z D _ U h
  have direct:longHit U h (portsUnion L D) (portsUnion Z D) ↔ ∃a∈L,∃b∈Z,longHit U h (D a) (D b):=by
    rw [union_left];simp_rw [union_right]
  unfold macroPortNet pairTable
  simp_rw [direct,start,stop,←ports]

/-- Every mesh may have a different finite critical cluster ensemble and a
different assignment of centers. The *port indices*, not clusters, are fixed
(appropriate on a Poisson count stratum). The same result applies at all
test times after the separate first-clock decisions stabilize. -/
theorem whole_port_network_limit {P I J:Type*} [Finite P] {l:Filter J}
    (port:I→P) (L Z:Finset P) {R:J→ℝ} {U:J→Set Site}
    (fu:∀n,(U n).Finite) (h r:J→ℕ) (site:J→P→Site) (D:J→P→Set Site)
    (B:J→I→Set Site) (literal:∀ᶠ n in l,∀i,D n (port i)=collar (B n i))
    {center:P→ℝ×ℝ} {H:Ensemble (ℝ×ℝ)} (bag:Tendsto (fun n=>meshBag (R n) (U n) (fu n) (h n)) l (𝓝 H))
    (points:∀p,Tendsto (fun n=>axialMesh (R n) (site n p)) l (𝓝 (center p)))
    (cap ρ:ℝ) (guard:ρ≤cap) (clean:∀p q,score cap ((center p,center q),H)≠ρ)
    (pos:∀ᶠ n in l,0<R n) (width:Tendsto (fun n=>(r n:ℝ)/R n) l (𝓝 ρ))
    (mesh:Tendsto (fun n=>1/R n) l (𝓝 0)) (preGuard:∀ᶠ n in l,(r n:ℝ)/R n≤cap)
    (fits:∀ᶠ n in l,∀p,boxAround (site n p) (r n)⊆D n p ∧ D n p⊆collar (boxAround (site n p) (r n))):
    let wire:=fun p q=>∃C∈H,(∃u∈C,dist (center p) u<ρ) ∧ (∃v∈C,dist (center q) v<ρ)
    ∀ᶠ n in l,macroPortNet (B n) (U n) (portsUnion L (D n)) (portsUnion Z (D n)) (h n)=pairTable port L Z wire:=by
  intro wire
  have one (p q:P):∀ᶠ n in l,longHit (U n) (h n) (D n p) (D n q) ↔ wire p q:=by
    have move:Tendsto (fun n=>portData (R n) (U n) (fu n) (h n) (site n p) (site n q)) l (𝓝 ((center p,center q),H)):=
      ((points p).prodMk_nhds (points q)).prodMk_nhds bag
    apply physical_cluster_wire_limit fu h r _ _ _ _ move cap ρ guard (clean p q) pos width mesh preGuard
    filter_upwards [fits] with n F;exact ⟨(F p).1,(F p).2,(F q).1,(F q).2⟩
  have all:∀ᶠ n in l,∀p q,longHit (U n) (h n) (D n p) (D n q) ↔ wire p q:=
    Filter.eventually_all.mpr (fun p=>Filter.eventually_all.mpr (one p))
  filter_upwards [all,literal] with n wires ports
  rw [literal_pair_table _ _ _ _ _ ports]
  exact congrArg (pairTable port L Z) (funext fun p=>funext fun q=>propext (wires p q))

#print axioms literal_pair_table
#print axioms whole_port_network_limit
end KiwiLean.R404.Triangular.GPSNetwork
