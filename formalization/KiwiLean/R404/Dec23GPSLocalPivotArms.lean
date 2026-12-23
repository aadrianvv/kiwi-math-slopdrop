import KiwiLean.R404.TriangularRectPivotalArms

/-! Any true triangular site pivotal for a connection between two terminal
sets in an arbitrary admissible region has genuine separated open and
closed arms at every scale with a protected surrounding box. The two
closed flanks come from the actual exterior separator of the failed
open connection. This is not a cyclic arm landing, RSW, or probability
assumption. -/
noncomputable section
open Real Set Function
open scoped Classical
namespace KiwiLean.R404.Triangular.GPSLocal
open Pivotal RectPivotal

def connects (D A B : Set Site) (w : Config) : Prop :=
  ∃ x ∈ A, ∃ y ∈ B, Walk (openSites w ∩ D) x y

theorem protected_pivot_arms {D A B : Set Site} {i : Site} {w : Config} {t : ℕ} (ht : 2≤t)
    (room : boxAround i (t+1) ⊆ D) (away : Disjoint (boxAround i (t+1)) (A∪B))
    (yes : connects D A B (Function.update w i true)) (no : ¬connects D A B (Function.update w i false)) :
    (∃ L H : OpenFlank (Function.update w i false) i t, Disjoint L.region H.region) ∧
    TwoClosedArms (Function.update w i false) i 2 t := by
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
  let P : ThroughPath i lo := ⟨x,y,p,simple,through,fun z hz ne => (off z hz ne).1⟩
  have A1 := P.two_flanks (show 1≤t by omega)
    (fun h => farx ((show latticeDist i x≤t from h).trans (Nat.le_succ t)))
    (fun h => fary ((show latticeDist i y≤t from h).trans (Nat.le_succ t)))
  refine ⟨A1,?_⟩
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
  apply twoClosedArms_of_no_shortcut (ω:=lo) (r:=1) (t:=t) (T:=t+1) ht (Nat.le_succ _) ac bc
    (wa.mono incl) (wb.mono incl)
  · change ¬latticeDist i a'≤t;omega
  · change ¬latticeDist i b'≤t;omega
  · intro shortcut
    exact no ⟨x,hx,y,hy,left.trans ((shortcut.mono (inter_subset_inter Subset.rfl room)).trans right)⟩

#print axioms protected_pivot_arms
end KiwiLean.R404.Triangular.GPSLocal
