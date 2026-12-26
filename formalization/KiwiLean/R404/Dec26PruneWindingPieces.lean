import KiwiLean.R404.Dec26ExteriorWiredGauge

/-! Exact pruning of arbitrarily many small physical pieces meeting a
single connected wired exterior.  We do not enumerate visits, assume
independent colours, or lose an error for each return.  The integer
potentials on all inactive pieces can be normalized on the SAME hub
and pasted, including pieces with many distinct contacts on that hub. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles
open Set LatticeWalkGraph
open scoped Classical
noncomputable section

def WindingEvent (S:Set Site)(x y:Site):Prop:=
  ∃a:Site,∃p:latticeWalkGraph.Walk a a,(∀z∈p.support,z∈S) ∧ differenceScan p x y≠0

def HasGauge (S:Set Site)(x y:Site)(g:Site→ℤ):Prop:=
  ∀u v,u∈S→v∈S→adjacent u v→differentialRay x y u v=g v-g u

theorem gauge_iff_no_winding (S:Set Site)(x y:Site):
    (∃g,HasGauge S x y g)↔¬WindingEvent S x y:=by
  constructor
  · rintro ⟨g,good⟩ ⟨a,p,h,nonzero⟩
    exact nonzero ((differential_from_edge_potential S x y g good p h).trans (sub_self ..))
  intro no
  apply exists_potential_if_no_differential_winding_walk
  intro a p good
  by_contra v
  exact no ⟨a,p,good,v⟩

/-- S contains the active pieces A and the connected hub C⊆A.
Off A, each adjacent pair lies in one remaining piece; an edge from a
remaining piece into A can attach anywhere on C, nowhere else. These
are deterministic set identities about the actual colouring. -/
theorem prune_winding_pieces {ι:Type*}(S A C:Set Site)(piece:ι→Set Site)(tag:Site→ι)
    (x y c:Site)(start:c∈C)(hub:C⊆A)(active:A⊆S)
    (conn:∀a∈C,∀b∈C,Walk C a b)
    (outside:∀u∈S,u∉A→u∈piece (tag u))
    (noJump:∀u∈S,∀v∈S,u∉A→v∉A→adjacent u v→tag u=tag v)
    (onlyHub:∀u∈S,∀v∈A,u∉A→adjacent u v→v∈C)
    (neutral:∀i,¬WindingEvent (C∪piece i) x y):
    WindingEvent S x y ↔ WindingEvent A x y:=by
  constructor
  · intro full
    by_contra hup
    obtain ⟨g,global⟩:=(gauge_iff_no_winding A x y).mpr hup
    choose f localGauge using fun i=>(gauge_iff_no_winding (C∪piece i) x y).mpr (neutral i)
    let T:Site→ℤ:=fun u=>if u∈A then g u else f (tag u) u - f (tag u) c + g c
    have agree (i:ι){u:Site}(h:u∈C):g u=f i u - f i c+g c:=by
      obtain ⟨q,ins⟩:=graph_path_of_walk (conn c start u h)
      have ag:=differential_from_edge_potential A x y g global q (fun z hz=>hub (ins z hz))
      have bg:=differential_from_edge_potential (C∪piece i) x y (f i) (localGauge i) q
        (fun z hz=>Or.inl (ins z hz))
      omega
    apply (gauge_iff_no_winding S x y).mp _ full
    refine ⟨T,?_⟩
    intro u v us vs e
    by_cases ua:u∈A
    · by_cases va:v∈A
      · simpa only [T,ite_eq_left ua,ite_eq_left va] using global u v ua va e
      have uc:=onlyHub v vs u ua va (adjacent_symm e)
      have step:=localGauge (tag v) u v (Or.inl uc) (Or.inr (outside v vs va)) e
      have ah:=agree (tag v) uc
      simp only [T,ite_eq_right va,ite_eq_left ua]
      omega
    by_cases va:v∈A
    · have vc:=onlyHub u us v va ua e
      have step:=localGauge (tag u) u v (Or.inr (outside u us ua)) (Or.inl vc) e
      have ah:=agree (tag u) vc
      simp only [T,ite_eq_right ua,ite_eq_left va]
      omega
    have eq:=noJump u us v vs ua va e
    have uu:u∈piece (tag v):=eq ▸ outside u us ua
    have step:=localGauge (tag v) u v (Or.inr uu) (Or.inr (outside v vs va)) e
    simp only [T,ite_eq_right ua,ite_eq_right va,eq]
    omega
  rintro ⟨a,p,inA,nonzero⟩
  exact ⟨a,p,fun z hz=>active (inA z hz),nonzero⟩

#print axioms prune_winding_pieces
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles
