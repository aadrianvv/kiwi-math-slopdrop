import KiwiLean.R404.Dec23GPSCommonTerminalGraph
import KiwiLean.R404.Dec23GPSProtectedPhysicalArms
import KiwiLean.R404.Dec23GPSUnstablePivot

/-! A true multi-circuit correlation can change only at a physical
alternating four-arm site in an allowed intermediate coloring. A terminal
is any macroscopic connected set which stays open in BOTH configurations,
for instance one of the nested open anchoring circuits. Representatives
are chosen AFTER the decisive site, so the estimate does not need to sum
over terminal paths, locations, possible intermediate fields, or tags. -/
noncomputable section
open Real Set Function
open scoped Classical
namespace KiwiLean.R404.Triangular.GPSLocal
open GPSNetwork.Overlap GPSCutoff

theorem wired_read {I:Type*} (i:I) (A:I→Set Site) (v:I→Site) (rep:∀k,v k∈A k) {U:Set Site}
    (wired:∀k,∀a∈A k,∀b∈A k,Walk U a b):
    common U A ↔ ∀k,Walk U (v i) (v k):=by
  constructor
  · rintro ⟨x,_,H⟩
    have path (k:I):Walk U x (v k):=by
      obtain ⟨z,hz,W⟩:=H k;exact W.trans (wired k z hz _ (rep k))
    exact fun k=>(path i).symm.trans (path k)
  · intro rows;exact ⟨v i,(rows i).1,fun k=>⟨v k,rep k,rows k⟩⟩

private theorem updates_split (E:Set Config) {x:Site} {w:Config} (p:w∈KiwiLean.R404.pivotal E x):
    ¬(Function.update w x false∈E ↔ Function.update w x true∈E):=by
  have form:flipAt x w=Function.update w x (!w x):=by
    funext j
    by_cases e:j=x
    · subst j;simp [flipAt]
    · rw [Function.update_of_ne e];unfold flipAt Function.update
      split
      · rename_i h;exact (e h).elim
      · rfl
  change ¬(w∈E ↔ flipAt x w∈E) at p
  rw [form] at p
  cases h:w x with
  | false=>
    have old:Function.update w x false=w:=by simpa only [h] using Function.update_eq_self (f:=w) x
    rw [old];simpa only [h,Bool.not_false] using p
  | true=>
    have old:Function.update w x true=w:=by simpa only [h] using Function.update_eq_self (f:=w) x
    rw [old];exact fun e=>p (by simpa only [h,Bool.not_true] using e.symm)

theorem protected_terminals {I:Type*} (i0:I) (D:Set Site) (T:Finset Site) (A:I→Set Site)
    {t:ℕ} (ht:2≤t) (room:∀x∈T,boxAround x (t+1)⊆D)
    (wide:∀k,∃a∈A k,∃b∈A k,2*(t+1)<latticeDist a b)
    (x y:Config) (weld:∀k,∀a∈A k,∀b∈A k,Walk ((openSites x∩openSites y)∩D) a b)
    (yes:common (openSites y∩(T:Set Site)) A) (inside:(T:Set Site)⊆D) (no:¬common (openSites x∩D) A):
    ∃z∈T,x z≠y z ∧ ∃w:Config,(∀b,w b=x b ∨ w b=y b) ∧ physicalArms z t w:=by
  let E:Set Config:={v|common (openSites v∩D) A}
  have raise {H K:Set Site} (sub:H⊆K) (h:common H A):common K A:=by
    obtain ⟨a,ma,Ar⟩:=h;refine ⟨a,sub ma,?_⟩
    intro k;obtain ⟨b,mb,ab⟩:=Ar k;exact ⟨b,mb,ab.mono sub⟩
  have mixed:mixture T x y∈E:=by
    apply raise (H:=openSites y∩(T:Set Site)) _ yes
    intro p hp;refine ⟨?_,inside hp.2⟩
    have m:p∈T:=hp.2
    change mixture T x y p=true
    unfold mixture
    split
    · exact hp.1
    · rename_i no;exact (no m).elim
  obtain ⟨z,mem,ne,w,among,piv⟩:=intermediate_flip E T x y (fun h=>no (h.mpr mixed))
  refine ⟨z,mem,ne,w,among,?_⟩
  let lo:=Function.update w z false
  let hi:=Function.update w z true
  have order:openSites lo∩D⊆openSites hi∩D:=by
    rintro a ⟨oa,ad⟩;refine ⟨?_,ad⟩
    by_cases q:a=z
    · subst a;simp [hi,openSites]
    · simpa only [lo,hi,openSites,mem_ofPred_eq,Function.update_of_ne q] using oa
  have flip:=updates_split E piv
  have upper:common (openSites hi∩D) A:=by by_contra bad;exact flip ⟨raise order,fun h=>(bad h).elim⟩
  have lower:¬common (openSites lo∩D) A:=fun H=>flip ⟨raise order,fun _=>H⟩
  have safe:((openSites x∩openSites y)∩D)⊆openSites lo∩D:=by
    rintro a ⟨⟨ax,ay⟩,ad⟩;refine ⟨?_,ad⟩
    have az:a≠z:=by rintro rfl;exact ne (ax.trans ay.symm)
    change Function.update w z false a=true
    rw [Function.update_of_ne az];exact (among a).elim (fun h=>h.trans ax) (fun h=>h.trans ay)
  have pick (k:I):∃a∈A k,a∉boxAround z (t+1):=by
    obtain ⟨a,ha,b,hb,L⟩:=wide k
    by_cases h:a∈boxAround z (t+1)
    · refine ⟨b,hb,?_⟩;intro q
      have tr:=latticeDist_triangle a z b;rw [latticeDist_comm a z] at tr
      change latticeDist z a≤t+1 at h;change latticeDist z b≤t+1 at q;omega
    · exact ⟨a,ha,h⟩
  choose v rep far using pick
  have L:=wired_read i0 A v rep (fun k a ha b hb=>(weld k a ha b hb).mono safe)
  have H:=wired_read i0 A v rep (fun k a ha b hb=>(weld k a ha b hb).mono (safe.trans order))
  obtain ⟨j,fail⟩:=not_forall.mp (fun h=>lower (L.mpr h))
  have ok:connects D {v i0} {v j} hi:=⟨_,rfl,_,rfl,(H.mp upper) j⟩
  have noPath:¬connects D {v i0} {v j} lo:=by rintro ⟨_,rfl,_,rfl,W⟩;exact fail W
  apply physical_pivot ht (room z mem) _ ok noPath
  apply disjoint_left.mpr;rintro s hs (hs'|hs')
  · exact far i0 (mem_singleton_iff.mp hs' ▸ hs)
  · exact far j (mem_singleton_iff.mp hs' ▸ hs)

#print axioms wired_read
#print axioms protected_terminals
end KiwiLean.R404.Triangular.GPSLocal
