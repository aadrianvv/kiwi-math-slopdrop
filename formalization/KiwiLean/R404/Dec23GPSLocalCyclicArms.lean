import KiwiLean.R404.Dec23GPSStarSectors
import KiwiLean.R404.Dec23GPSCycleFork
import KiwiLean.R404.Dec23GPSLocalPivotArms

/-! A true single-hexagon pivotal has four disjoint arms, with alternating
colors in the cyclic order of its actual six neighbors. No branch reads
the central site, and every branch is clipped at the literal max-radius
t. The two closed paths use the actual incident darts of the separating
cycle in the two different open-path sectors, not arbitrary nearby arms. -/
noncomputable section
open Real Set Function
open scoped Classical
namespace KiwiLean.R404.Triangular.GPSLocal
open Pivotal RectPivotal PlaneCell

def Ray.rebase {w : Config} {col : Bool} {i a b : Site} {t : ℕ} (u : Ray w col i a t) (e : a=b) :
    Ray w col i b t := ⟨u.region,u.target,u.good,u.far,e ▸ u.walk⟩

def Ray.recolor {w v : Config} {col : Bool} {i a : Site} {t : ℕ} (u : Ray w col i a t)
    (e : EqOn w v ((boxAround i t) \ {i})) : Ray v col i a t :=
  ⟨u.region,u.target,fun z hz => ⟨(u.good z hz).1,(e ⟨(u.good z hz).2.2,(u.good z hz).1⟩).symm.trans (u.good z hz).2.1,
      (u.good z hz).2.2⟩,u.far,u.walk⟩

structure CyclicRays (w : Config) (i : Site) (t : ℕ) where
  a : Fin 6
  j : Fin 6
  b : Fin 6
  k : Fin 6
  forward : cyclicBetween a j b
  backward : cyclicBetween b k a
  whiteA : Ray w true i (starRay i a) t
  blackJ : Ray w false i (starRay i j) t
  whiteB : Ray w true i (starRay i b) t
  blackK : Ray w false i (starRay i k) t
  whites : Disjoint whiteA.region whiteB.region
  blacks : Disjoint blackJ.region blackK.region

theorem gaps_distinct {a j b k : Fin 6} (ab : a≠b) (f : cyclicBetween a j b) (g : cyclicBetween b k a) :
    j≠k := by
  rintro rfl
  by_cases h : a<b
  · rw [cyclicBetween,ite_eq_left h] at f
    rw [cyclicBetween,ite_eq_right (not_lt.mpr h.le)] at g
    obtain ⟨q,r⟩ := f;rcases g with g|g <;> omega
  · have h' : b<a := lt_of_le_of_ne (le_of_not_gt h) ab.symm
    rw [cyclicBetween,ite_eq_right h] at f
    rw [cyclicBetween,ite_eq_left h'] at g
    obtain ⟨q,r⟩ := g;rcases f with f|f <;> omega

theorem protected_cyclic_pivot {D A B : Set Site} {i : Site} {w : Config} {t : ℕ} (ht : 2≤t)
    (room : boxAround i (t+1) ⊆ D) (away : Disjoint (boxAround i (t+1)) (A∪B))
    (yes : connects D A B (Function.update w i true)) (no : ¬connects D A B (Function.update w i false)) :
    Nonempty (CyclicRays w i t) := by
  let lo := Function.update w i false
  let hi := Function.update w i true
  obtain ⟨x,hx,y,hy,W⟩ := yes
  obtain ⟨p,simple,use⟩ := exists_simple_walk W
  have farx : x∉boxAround i (t+1) := fun h => disjoint_left.mp away h (Or.inl hx)
  have fary : y∉boxAround i (t+1) := fun h => disjoint_left.mp away h (Or.inr hy)
  have off (z : Site) (hz : z∈p.support) (ne : z≠i) : z∈openSites lo ∩ D := by
    obtain ⟨a,b⟩ := use z hz
    exact ⟨by simpa only [lo,openSites,mem_ofPred_eq,Function.update_of_ne ne] using a,b⟩
  have through : i∈p.support := by
    by_contra miss
    apply no
    refine ⟨x,hx,y,hy,?_⟩
    have H := (walk_interval p (Nat.zero_le p.length) le_rfl).mono (show p.getVert '' Icc 0 p.length ⊆ openSites lo ∩ D by
      rintro _ ⟨j,_,rfl⟩; exact off _ (p.getVert_mem_support j) (fun e => miss (e ▸ p.getVert_mem_support j)))
    simpa only [p.getVert_zero,p.getVert_length] using H
  obtain ⟨k,ki,kn⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp through
  have zero : i∈boxAround i (t+1) := by simp [boxAround,latticeDist_self]
  have kp : 0<k := by
    by_contra! h
    rw [show k=0 by omega,p.getVert_zero] at ki
    exact farx (ki ▸ zero)
  have kl : k<p.length := by
    refine lt_of_le_of_ne kn (fun e => ?_)
    rw [e,p.getVert_length] at ki
    exact fary (ki ▸ zero)
  let a := p.getVert (k-1)
  let b := p.getVert (k+1)
  have ac : a∈boxAround i 1 := by
    have adj := p.adj_getVert_succ (show k-1<p.length by omega)
    rw [show k-1+1=k by omega,ki] at adj
    exact adjacent_latticeDist_le_one (adjacent_symm adj)
  have bc : b∈boxAround i 1 := by
    have adj := p.adj_getVert_succ kl
    rw [ki] at adj
    exact adjacent_latticeDist_le_one adj
  have seg (j : ℕ) (jle : j≤p.length) (diff : j≠k) : p.getVert j∈openSites lo ∩ D :=
    off _ (p.getVert_mem_support _) (fun e => diff (simple.getVert_injOn jle kn (e.trans ki.symm)))
  have left : Walk (openSites lo ∩ D) x a := by
    have H := (walk_interval p (Nat.zero_le (k-1)) (show k-1≤p.length by omega)).mono
      (show p.getVert '' Icc 0 (k-1) ⊆ openSites lo ∩ D by
        rintro _ ⟨j,hj,rfl⟩; exact seg j (by have := hj.2;omega) (by have := hj.2;omega))
    simpa only [p.getVert_zero] using H
  have right : Walk (openSites lo ∩ D) b y := by
    have H := (walk_interval p (show k+1≤p.length by omega) le_rfl).mono
      (show p.getVert '' Icc (k+1) p.length ⊆ openSites lo ∩ D by
        rintro _ ⟨j,hj,rfl⟩; exact seg j hj.2 (by have := hj.1;omega))
    simpa only [p.getVert_length] using H
  obtain ⟨a',fa,wa⟩ := walk_first_hit_radius_prefix left.symm
    (show a∈boxAround i (t+1) from (show latticeDist i a≤1 from ac).trans (by omega)) farx
  obtain ⟨b',fb,wb⟩ := walk_first_hit_radius_prefix right
    (show b∈boxAround i (t+1) from (show latticeDist i b≤1 from bc).trans (by omega)) fary
  have incl : (openSites lo ∩ D) ∩ boxAround i (t+1) ⊆ openSites lo ∩ boxAround i (t+1) :=
    fun z hz => ⟨hz.1.1,hz.2⟩

  have noShort : ¬Walk (openSites lo ∩ boxAround i (t+1)) a b := by
    intro shortcut
    exact no ⟨x,hx,y,hy,left.trans ((shortcut.mono (inter_subset_inter Subset.rfl room)).trans right)⟩
  have farA : a'∉boxAround i t := by change ¬latticeDist i a'≤t;omega
  have farB : b'∉boxAround i t := by change ¬latticeDist i b'≤t;omega
  obtain ⟨C,separate,_,farC,closedC⟩:=exists_shortcut_separator_crossing_annulus ac bc (wa.mono incl) (wb.mono incl) farA farB noShort
  have oa : a∉C.vertices := by
    intro ca
    have z := closedC a ca ((show latticeDist i a≤1 from ac).trans (by omega))
    have L : lo a=true := left.target_mem.1
    simp [z] at L
  have ob : b∉C.vertices := by
    intro cb
    have z := closedC b cb ((show latticeDist i b≤1 from bc).trans (by omega))
    have L : lo b=true := right.1.1
    simp [z] at L
  have adjA : adjacent i a := by
    have e:=p.adj_getVert_succ (show k-1<p.length by omega)
    rw [show k-1+1=k by omega,ki] at e;exact adjacent_symm e
  have adjB : adjacent i b := by
    have e:=p.adj_getVert_succ kl;rw [ki] at e;exact e
  obtain ⟨aidx,ea⟩ := starRay_surjective_neighbor adjA
  obtain ⟨bidx,eb⟩ := starRay_surjective_neighbor adjB
  have neq : a≠b := fun eq => separate (eq ▸ C.center_mem_inside oa)
  obtain ⟨j,l,jf,lb,cj,cl⟩ := actual_star_sectors C aidx bidx (by rwa [ea]) (by rwa [eb]) (by rwa [ea,eb])
  have dj : starRay i j ≠ starRay i l := fun e => gaps_distinct (fun f => neq (ea.symm.trans ((congrArg (starRay i) f).trans eb))) jf lb (starRay_injective i e)
  have imem : i∈C.vertices := cj.elim (fun h => (C.edge_endpoints_mem_vertices h).1) (fun h => (C.edge_endpoints_mem_vertices h).2)
  obtain ⟨u,v,ex,RA,RB,db⟩:=C.actual_cycle_fork (show 1≤t by omega) imem farC
    (fun z hz small => closedC z hz ((show latticeDist i z≤t from small).trans (Nat.le_succ t)))
  have ej := ex _ cj
  have el := ex _ cl
  have matchBlack : (starRay i j=u ∧ starRay i l=v) ∨ (starRay i j=v ∧ starRay i l=u) := by
    rcases ej with e|e <;> rcases el with f|f <;> grind
  have liftC : EqOn lo w (boxAround i t \ {i}) := fun {z} hz => Function.update_of_ne (show z≠i from hz.2) false w
  let I := Icc 0 (k-1)
  let J := Icc (k+1) p.length
  have swi : Walk (p.getVert '' I) a x := by
    simpa only [I,p.getVert_zero] using (walk_interval p (Nat.zero_le (k-1)) (show k-1≤p.length by omega)).symm
  have swj : Walk (p.getVert '' J) b y := by simpa only [J,p.getVert_length] using walk_interval p (show k+1≤p.length by omega) le_rfl
  obtain ⟨xa,atRad,wi⟩:=walk_first_hit_radius_prefix swi ((show latticeDist i a≤1 from ac).trans (by omega))
    (fun fn => farx ((show latticeDist i x≤t from fn).trans (Nat.le_succ t)))
  obtain ⟨yb,btRad,wj⟩:=walk_first_hit_radius_prefix swj ((show latticeDist i b≤1 from bc).trans (by omega))
    (fun fn => fary ((show latticeDist i y≤t from fn).trans (Nat.le_succ t)))
  have good (q : ℕ) (ln : q≤p.length) (diff : q≠k) : p.getVert q≠i ∧ w (p.getVert q)=true := by
    have offq : p.getVert q≠i := fun e => diff (simple.getVert_injOn ln kn (e.trans ki.symm))
    exact ⟨offq,by simpa only [lo,openSites,mem_ofPred_eq,Function.update_of_ne offq] using (seg q ln diff).1⟩
  let O : Ray w true i a t := ⟨(p.getVert '' I)∩boxAround i t,xa,(by
    rintro z ⟨⟨q,hq,rfl⟩,hz⟩
    obtain ⟨ne,col⟩:=good q (by have := hq.2;omega) (by have := hq.2;omega)
    exact ⟨ne,col,hz⟩),atRad,wi⟩
  let P : Ray w true i b t := ⟨(p.getVert '' J)∩boxAround i t,yb,(by
    rintro z ⟨⟨q,hq,rfl⟩,hz⟩
    obtain ⟨ne,col⟩:=good q hq.2 (by have := hq.1;omega)
    exact ⟨ne,col,hz⟩),btRad,wj⟩
  have disW : Disjoint O.region P.region := by
    apply disjoint_left.mpr
    rintro z ⟨⟨q,hq,rfl⟩,_⟩ ⟨⟨r,hr,er⟩,_⟩
    have same := simple.getVert_injOn hr.2 (show q≤p.length by have := hq.2;omega) er
    have h₀:=hq.2;have h₁:=hr.1;omega
  rcases matchBlack with ⟨ju,lv⟩|⟨jv,lu⟩
  · exact ⟨⟨aidx,j,bidx,l,jf,lb,O.rebase ea.symm,(RA.recolor liftC).rebase ju.symm,P.rebase eb.symm,(RB.recolor liftC).rebase lv.symm,disW,db⟩⟩
  · exact ⟨⟨aidx,j,bidx,l,jf,lb,O.rebase ea.symm,(RB.recolor liftC).rebase jv.symm,P.rebase eb.symm,(RA.recolor liftC).rebase lu.symm,disW,db.symm⟩⟩
#print axioms protected_cyclic_pivot
end KiwiLean.R404.Triangular.GPSLocal
