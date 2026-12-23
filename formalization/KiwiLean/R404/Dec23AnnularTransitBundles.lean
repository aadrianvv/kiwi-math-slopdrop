import KiwiLean.R404.Dec23TwoArmsOfTransit
/-! Pairwise-disjoint sub-bundles combine without spending multiplicity. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set Function Pivotal RectPivotal
open scoped Classical

def recut {ι:Type*}{U:ι→Set Site}{x:Site}{r s t:ℕ}(A:ColorArmBundle ι U x r t)
    (rs:r<s)(st:s≤t):ColorArmBundle ι (fun i=>U i∩(boxAround x (s-1))ᶜ) x s t:=by
  have one(i:ι):∃z,latticeDist x z=s ∧ Walk (A.region i∩(boxAround x (s-1))ᶜ) z (A.target i):=by
    apply after_last_inner (by omega) (A.walk i)
    · exact (show latticeDist x (A.source i)≤r from A.starts i).trans (by omega)
    · intro h
      have hh:latticeDist x (A.target i)≤s-1:=h
      rw [A.ends] at hh
      omega
  choose z hz path using one
  refine ⟨fun i=>A.region i∩(boxAround x (s-1))ᶜ,z,A.target,?_,?_,fun i=>(hz i).le,A.ends,path⟩
  · intro i j ne
    exact (A.disjoint ne).mono inter_subset_left inter_subset_left
  · intro i y hy
    exact ⟨⟨(A.colored i hy.1).1,hy.2⟩,(A.colored i hy.1).2⟩

theorem closed_pair_bundle {w:Config}{x:Site}{r t:ℕ}(B:TwoClosedArms w x r t):
    Nonempty (ColorArmBundle (Fin 2) (fun _=>{z|w z=false}) x r t):=by
  obtain ⟨U,V,a,b,u,v,sep,hU,hV,ha,hb,hu,hv,haw,hbw⟩:=B
  refine ⟨⟨![U,V],![a,b],![u,v],?_,?_,?_,?_,?_⟩⟩
  · intro i j ne
    fin_cases i <;> fin_cases j
    · exact (ne rfl).elim
    · exact sep
    · exact sep.symm
    · exact (ne rfl).elim
  · intro i;fin_cases i
    · exact hU
    · exact hV
  · intro i;fin_cases i
    · exact ha
    · exact hb
  · intro i;fin_cases i
    · exact hu
    · exact hv
  · intro i;fin_cases i
    · exact haw
    · exact hbw

def annularJoin {ι:Type*}{w:Config}{x:Site}{s t:ℕ}
    (A:ColorArmBundle ι (fun _=>openSites w ∩ (boxAround x (s-1))ᶜ) x s t)
    (B:ColorArmBundle (Fin 2) (fun _=>{z|w z=false} ∩ (boxAround x (s-1))ᶜ) x s t):
    ColorArmBundle (ι⊕Fin 2) (fun i=>pivotalColors w i ∩ (boxAround x (s-1))ᶜ) x s t:=by
  refine ⟨Sum.elim A.region B.region,Sum.elim A.source B.source,Sum.elim A.target B.target,?_,?_,?_,?_,?_⟩
  · rintro (i|i) (j|j) ne
    · exact A.disjoint (fun e=>ne (congrArg Sum.inl e))
    · exact disjoint_left.mpr fun _ wht blk=>Bool.false_ne_true (((B.colored j blk).1.1).symm.trans (A.colored i wht).1.1)
    · exact disjoint_left.mpr fun _ blk wht=>Bool.false_ne_true (((B.colored i blk).1.1).symm.trans (A.colored j wht).1.1)
    · exact B.disjoint (fun e=>ne (congrArg Sum.inr e))
  · rintro (i|i)
    · exact A.colored i
    · exact B.colored i
  · rintro (i|i)
    · exact A.starts i
    · exact B.starts i
  · rintro (i|i)
    · exact A.ends i
    · exact B.ends i
  · rintro (i|i)
    · exact A.walk i
    · exact B.walk i

def dualTransit {U:Fin 2→Set Site}{x:Site}{s t:ℕ}
    (D:Pairwise (Disjoint on U))
    (W:∀i,ColorArmBundle (Fin 2) (fun _=>U i∩(boxAround x (s-1))ᶜ) x s t):
    ColorArmBundle (Fin 4) (fun _=>(⋃i,U i)∩(boxAround x (s-1))ᶜ) x s t:=by
  let e:Fin 4≃Fin 2×Fin 2:=(Fintype.equivOfCardEq (by decide))
  refine ⟨fun j=>(W (e j).1).region (e j).2,fun j=>(W (e j).1).source (e j).2,
    fun j=>(W (e j).1).target (e j).2,?_,?_,fun j=>(W (e j).1).starts _,fun j=>(W (e j).1).ends _,fun j=>(W (e j).1).walk _⟩
  · intro i j ne
    by_cases h:(e i).1=(e j).1
    · have h2:(e i).2≠(e j).2:=fun eq=>ne (e.injective (Prod.ext h eq))
      change Disjoint ((W (e i).1).region (e i).2) ((W (e j).1).region (e j).2)
      rw [h];exact (W (e j).1).disjoint h2
    · exact (D h).mono (fun z hz=>((W (e i).1).colored _ hz).1.1) (fun z hz=>((W (e j).1).colored _ hz).1.1)
  · intro i z hz
    obtain ⟨⟨given,out⟩,inside⟩:=(W (e i).1).colored (e i).2 hz
    exact ⟨⟨mem_iUnion.mpr ⟨_,given⟩,out⟩,inside⟩

#print axioms recut
#print axioms annularJoin
#print axioms dualTransit
end KiwiLean.R404.Triangular.ArmMenger