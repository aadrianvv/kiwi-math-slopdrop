import KiwiLean.R404.Dec25CorridorOnlyFaceTiles
import KiwiLean.R404.Dec25CorridorHexFaceArms

/-! Converse to drawing annular arms between honest shared faces.  A
compact connected piece only uses the colored tiles it meets, and at a
shared midpoint exactly one eligible annulus site exists. Different
colors are disjoint as site sets without *any* continuum separation
between them. Only traces of the same color need distinct site carriers. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
open Set Clock GPSQuad Metric
open scoped Classical Topology

theorem walk_in_carried_tiles {R:ℝ}(rp:0 < R){K:Set GPSPlane.Plane}
    (cp:IsCompact K)(co:IsPreconnected K)(W:Set Site)(cover:K⊆⋃z∈W,tile R z)
    {a b:Site}(aw:a∈W)(bw:b∈W)(aK:(K∩tile R a).Nonempty)(bK:(K∩tile R b).Nonempty):
    Walk W a b:=by
  let c:Config:=fun z=>decide (z∈W)
  have sites:openSites c=W:=by ext z;simp [c,openSites]
  have C:K⊆region R c:=by simpa only [region,sites] using cover
  exact sites ▸ region_walk rp cp co C (sites.symm ▸ aw) (sites.symm ▸ bw) aK bK

def touched (R:ℝ)(K:Set GPSPlane.Plane)(V:Set Site):Set Site:={z|z∈V ∧ (K∩tile R z).Nonempty}

theorem distinct_same_colour_carriers {R:ℝ}(rp:0 < R){A B:Set GPSPlane.Plane}{V W:Set Site}
    (gap:∀a∈A,∀b∈B,(4/3:ℝ)/R < dist a b):Disjoint (touched R A V) (touched R B W):=by
  apply disjoint_left.mpr
  rintro z ⟨_,a,az,ta⟩ ⟨_,b,bz,tb⟩
  have sm:=cell_span rp (i:=z) (j:=z) ta tb
  simp only [latticeDist_self,Nat.cast_zero,mul_zero,add_zero] at sm
  exact (gap _ az _ bz).not_ge sm

/-- A four-witness certificate not requiring different exterior neighbors,
nor any separation for opposite colors. Every curve may be replaced
by an arbitrary compact connected set. -/
theorem faces_of_compact_carriers {R:ℝ}(rp:0 < R){s:ℕ}{O:Set Site}{u:Config}{φ:Bool}
    (a b x y:Fin 4→Site)(K:Fin 4→Set GPSPlane.Plane)(V:Fin 4→Set Site)
    (inn:∀i,x i∈boxAround 0 s)(out:∀i,y i∉O)
    (ax:∀i,adjacent (a i) (x i))(by':∀i,adjacent (b i) (y i))
    (ord:StrictMono (fun i=>Nolin.rimKey (s+1) (a i)))
    (legal:∀i z,z∈V i→z∈O ∧ z∉boxAround 0 s ∧ u z=parityColor φ i)
    (start:∀i,midpoint ℝ (scaled R (a i)) (scaled R (x i))∈K i)
    (stop:∀i,midpoint ℝ (scaled R (b i)) (scaled R (y i))∈K i)
    (cp:∀i,IsCompact (K i))(co:∀i,IsPreconnected (K i))
    (cover:∀i,K i⊆⋃ z∈V i,tile R z)
    (same:∀i j,i≠j → parityColor φ i=parityColor φ j →
       Disjoint (touched R (K i) (V i)) (touched R (K j) (V j))):
    u∈literalAnnulus O s:=by
  let W i:=touched R (K i) (V i)
  have core (i:Fin 4){d f:Site}(df:adjacent d f)
      (bad:f∉V i)(m:midpoint ℝ (scaled R d) (scaled R f)∈K i):d∈W i:=by
    obtain ⟨j,jv,jt⟩:=mem_iUnion₂.mp (cover i m)
    rcases (midpoint_only_two rp df).mp jt with eq|eq
    · subst j
      exact ⟨jv,_,m,jt⟩
    exact (bad (eq ▸ jv)).elim
  have inside (i:Fin 4):a i∈W i:=core i (ax i) (fun v=>(legal i _ v).2.1 (inn i)) (start i)
  have outside (i:Fin 4):b i∈W i:=core i (by' i) (fun v=>out i (legal i _ v).1) (stop i)
  have walks(i:Fin 4):Walk (W i) (a i) (b i):=by
    apply walk_in_carried_tiles rp (cp i) (co i) _ _ (inside i) (outside i) (inside i).2 (outside i).2
    intro z h
    obtain ⟨w,ok,t⟩:=mem_iUnion₂.mp (cover i h)
    exact mem_iUnion₂.mpr ⟨w,⟨ok,z,h,t⟩,t⟩
  choose p hp using fun i=>LatticeWalkGraph.walk_with_support (walks i)
  have used(i:Fin 4)(z:Site)(h:z∈(p i).bypass.support):z∈W i:=
    hp i z ((p i).support_bypass_subset_support h)
  refine ⟨⟨φ,a,b,fun i=>⟨_,inn i,ax i⟩,fun i=>⟨_,out i,by' i⟩,ord,
    fun i=>(p i).bypass,fun i=>(p i).bypass_isPath,?_,fun i z hit=>legal i z (used i z hit).1⟩⟩
  intro i j ij
  apply disjoint_left.mpr
  intro z zi zj
  have a':=used i z zi
  have b':=used j z zj
  have colour:=((legal i z a'.1).2.2).symm.trans (legal j z b'.1).2.2
  exact disjoint_left.mp (same i j ij colour) a' b'

#print axioms walk_in_carried_tiles
#print axioms distinct_same_colour_carriers
#print axioms faces_of_compact_carriers
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
end
