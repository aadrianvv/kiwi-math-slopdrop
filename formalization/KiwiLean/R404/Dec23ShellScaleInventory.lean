import KiwiLean.R404.Dec23SaturatedAnnularSix
/-! Record only the dying shells of the cut, not any vertex location.
Every untouched contiguous block carries a true four-arm test, and after
the first recorded transition it carries a true six-arm test, including
for the six-arm event itself. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set Function Pivotal RectPivotal GPSLocal
open scoped Classical

def shellTimeFlag (k:ℕ)(c:Site)(r T:ℕ)(v:Site):Set Config:=
  {w|shellArms k (update w v true) c r T ∧ ¬shellArms k (update w v false) c r T}

theorem finite_bracket (R:ℕ→ℕ){i j d:ℕ}(ij:i≤j)(lo:R i≤d)(hi:d<R (j+1)):
    ∃v,i≤v ∧ v≤j ∧ R v≤d ∧ d<R (v+1):=by
  induction j with
  | zero=>have eq:i=0:=by omega
          subst i;exact ⟨0,le_rfl,le_rfl,lo,hi⟩
  | succ j ih=>
    by_cases start:i=j+1
    · exact ⟨i,le_rfl,ij,lo,by rwa [start]⟩
    by_cases h:R (j+1)≤d
    · exact ⟨j+1,ij,le_rfl,h,hi⟩
    · obtain ⟨v,a,b,c,e⟩:=ih (by omega) (lt_of_not_ge h)
      exact ⟨v,a,b.trans (Nat.le_succ j),c,e⟩

def deadLayers {c:Site}{T:ℕ}(v:Board c T)(Z:Finset (Board c T))(R:ℕ→ℕ)(N:ℕ):Finset ℕ:=
  (Finset.range N).filter (fun j=>∃z∈Z,R j≤latticeDist v.val z.val ∧ latticeDist v.val z.val<R (j+1))

theorem dead_card {c:Site}{T:ℕ}(v:Board c T)(Z:Finset (Board c T)){R:ℕ→ℕ}(up:Monotone R)(N:ℕ):
    (deadLayers v Z R N).card≤Z.card:=by
  let B:=deadLayers v Z R N
  have pick(j:↥B):∃z:↥Z,R j.val≤latticeDist v.val z.val.val ∧ latticeDist v.val z.val.val<R (j.val+1):=by
    obtain ⟨z,mem,lo,hi⟩:=(Finset.mem_filter.mp j.property).2
    exact ⟨⟨z,mem⟩,lo,hi⟩
  choose z valid using pick
  have neq {i j:↥B}(ij:i.val<j.val)(eq:z i=z j):False:=by
    have d:=up (show i.val+1≤j.val by omega)
    have h:=(valid i).2
    rw [eq] at h
    exact not_lt_of_ge ((valid j).1.trans' d) h
  have inj:Injective z:=by
    intro i j h
    apply Subtype.ext
    rcases lt_trichotomy i.val j.val with l|e|l
    · exact (neq l h).elim
    · exact e
    · exact (neq l h.symm).elim
  simpa only [Fintype.card_coe, B] using Fintype.card_le_of_injective z inj

def gridEvidence (v:Site)(R:ℕ→ℕ)(N:ℕ)(B:Finset ℕ):Set Config:=
  {w|∀i j:ℕ,i≤j→j<N→Disjoint (Finset.Icc i j) B→
     shellArms (if (∃ h ∈ B, h < i) then 4 else 2) w v (R i) (R (j+1)-1)}

theorem positive_pivot_scale_inventory {c:Site}{r T k N:ℕ}(v:Board c T)(R:ℕ→ℕ)
    (up:StrictMono R)(r0:3≤R 0)
    (room:boxAround v.val (R N)⊆boxAround c T∩(boxAround c (r-1))ᶜ)
    (apart:Disjoint (boxAround v.val (R N)) (boxAround c r∪{y|latticeDist c y=T})):
    shellTimeFlag k c r T v.val ⊆ ⋃B∈(Finset.range N).powerset.filter (fun B=>B.card<k),gridEvidence v.val R N B:=by
  intro w flag
  obtain ⟨_,Z,sz,out,_,hit,miss⟩:=annular_pivot_exact_defects v flag.1 flag.2
  let B:=deadLayers v Z R N
  have sub:B⊆Finset.range N:=Finset.filter_subset _ _
  have small:B.card<k:=(dead_card v Z up.monotone N).trans_lt (by omega)
  refine mem_iUnion.mpr ⟨B,mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr sub,small⟩,?_⟩⟩
  intro i j ij jN clean
  let a:=R i
  let b:=R (j+1)-1
  have a3:3≤a:=r0.trans (up.monotone (Nat.zero_le i))
  have startStop:a≤b:=by have h:=up (show i<j+1 by omega);dsimp only [a,b];omega
  have bt:b+1≤R N:=by have pos:=r0.trans (up.monotone (Nat.zero_le (j+1)));have h:=up.monotone (show j+1≤N by omega);dsimp only [b];omega
  have project:boxAround v.val (b+1)⊆boxAround v.val (R N):=fun y hy=>(show latticeDist v.val y≤b+1 from hy).trans bt
  have safe:Disjoint (boxAround v.val b∩(boxAround v.val (a-1))ᶜ) (Subtype.val '' (Z:Set (Board c T))):=by
    apply disjoint_left.mpr
    rintro _ hg ⟨u,mem,rfl⟩
    have maxD:latticeDist v.val u.val≤R (j+1)-1:=hg.1
    have minD:¬latticeDist v.val u.val≤R i-1:=hg.2
    have pos:0<R (j+1):=lt_of_lt_of_le (by omega:0<R 0) (up.monotone (Nat.zero_le _))
    obtain ⟨h,ih,hj,low,hi⟩:=finite_bracket R ij (by omega:R i≤latticeDist v.val u.val) (by omega:latticeDist v.val u.val<R (j+1))
    have dead:h∈B:=Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),u,mem,low,hi⟩
    exact Finset.disjoint_left.mp clean (Finset.mem_Icc.mpr ⟨ih,hj⟩) dead
  by_cases earlier : (∃ h ∈ B, h < i)
  · rw [ite_eq_left earlier]
    obtain ⟨h,dead,hi⟩:=earlier
    obtain ⟨u,mem,_,dh⟩:=(Finset.mem_filter.mp dead).2
    have upper:=up.monotone (show h+1≤ i by omega)
    have inner:latticeDist v.val u.val≤a-1:=by dsimp only [a];omega
    exact six_with_some_inner_cut v Z sz out flag.1 hit miss a3 startStop (project.trans room) (apart.mono_left project) safe ⟨u,mem,inner⟩
  · rw [ite_eq_right earlier]
    exact (protected_mask_rays v Z hit miss a3 startStop (project.trans room) (apart.mono_left project) safe).1

#print axioms dead_card
#print axioms positive_pivot_scale_inventory
end KiwiLean.R404.Triangular.ArmMenger