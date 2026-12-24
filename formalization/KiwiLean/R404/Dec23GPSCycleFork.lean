import KiwiLean.R404.TriangularShortcutClosedArms

/-! Trim the two actual arcs of a simple separating cycle to radius t,
starting precisely on its two incident edges, without using the pivot.
This retains the angular landing data discarded by the older flank event. -/
noncomputable section
open Set Relation Function
open scoped Classical
namespace KiwiLean.R404.Triangular

structure GPSLocal.Ray (w : Config) (color : Bool) (x a : Site) (t : ℕ) where
  region : Set Site
  target : Site
  good : ∀z∈region,z≠x ∧ w z=color ∧ z∈boxAround x t
  far : latticeDist x target=t
  walk : Walk region a target

namespace LatticeCycle

def gpsTour (C : LatticeCycle) (i : ℕ) : Site :=
  C.vertex (⟨i%(C.order+1),Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (C.order+1)).castSucc

theorem gpsTour_period (C : LatticeCycle) (i : ℕ) : C.gpsTour (i+(C.order+1)) = C.gpsTour i := by
  unfold gpsTour
  congr 2
  exact Fin.ext (Nat.add_mod_right _ _)

theorem gpsTour_range (C : LatticeCycle) (x : Site) :
    x ∈ C.vertices ↔ ∃ k < C.order+1, C.gpsTour k = x := by
  constructor
  · rintro ⟨i,rfl⟩
    refine Fin.lastCases ?_ (fun j => ?_) i
    · refine ⟨0,Nat.succ_pos _,?_⟩
      rw [C.closes]
      rfl
    · refine ⟨j.val,j.isLt,?_⟩
      unfold gpsTour
      congr 2
      exact Fin.ext (Nat.mod_eq_of_lt j.isLt)
  · rintro ⟨k,_,rfl⟩
    exact ⟨_,rfl⟩

theorem gpsTour_mem (C : LatticeCycle) (k : ℕ) : C.gpsTour k ∈ C.vertices := ⟨_,rfl⟩

theorem gpsTour_adjacent (C : LatticeCycle) (k : ℕ) :
    adjacent (C.gpsTour k) (C.gpsTour (k+1)) := by
  let n := C.order+1
  let j := k%n
  have hn : 0 < n := Nat.succ_pos _
  have hj : j < n := Nat.mod_lt _ hn
  have hmod : (k+1)%n = (j+1)%n := by
    conv_lhs => rw [Nat.add_mod]
    conv_rhs => rw [Nat.add_mod]
    simp only [j,Nat.mod_mod]
  let i : Fin (C.order+1) := ⟨j,hj⟩
  have he := C.edge i
  have hsource : C.gpsTour k = C.vertex i.castSucc := rfl
  by_cases h : j+1 < n
  · have htarget : C.gpsTour (k+1) = C.vertex i.succ := by
      unfold gpsTour
      congr 1
      apply Fin.ext
      change (k+1)%n = j+1
      exact hmod.trans (Nat.mod_eq_of_lt h)
    simpa only [hsource,htarget] using he
  · have hLast : j+1 = n := by omega
    have hEnd : i.succ = Fin.last (C.order+1) := Fin.ext hLast
    have htarget : C.gpsTour (k+1) = C.vertex 0 := by
      unfold gpsTour
      congr 1
      apply Fin.ext
      change (k+1)%n = 0
      rw [hmod,hLast,Nat.mod_self]
    rw [hEnd,C.closes] at he
    simpa only [hsource,htarget] using he

theorem gpsTour_eq_of_same_period {C : LatticeCycle} {k a b : ℕ}
    (ha₁ : k ≤ a) (ha₂ : a < k+(C.order+1)) (hb₁ : k ≤ b) (hb₂ : b < k+(C.order+1))
    (h : C.gpsTour a = C.gpsTour b) : a = b := by
  wlog hab : a ≤ b generalizing a b
  · exact (this hb₁ hb₂ ha₁ ha₂ h.symm (by omega)).symm
  have he : a ≡ b [MOD C.order+1] :=
    congrArg Fin.val (C.simple (show C.gpsTour a = C.gpsTour b from h))
  by_contra hn
  have hdvd := (Nat.modEq_iff_dvd' hab).mp he
  have hh := Nat.le_of_dvd (show 0 < b-a by omega) hdvd
  omega

theorem gpsTour_walk_interval (C : LatticeCycle) {i j : ℕ} (hij : i ≤ j) :
    Walk (C.gpsTour '' Icc i j) (C.gpsTour i) (C.gpsTour j) := by
  have h (k : ℕ) (hk : k ≤ j-i) : Walk (C.gpsTour '' Icc i j) (C.gpsTour i) (C.gpsTour (i+k)) := by
    induction k with
    | zero =>
      rw [add_zero]
      exact Walk.refl (show C.gpsTour i ∈ C.gpsTour '' Icc i j from ⟨i,⟨le_rfl,hij⟩,rfl⟩)
    | succ k ih =>
      have hw := ih (by omega)
      have ht : C.gpsTour (i+(k+1)) ∈ C.gpsTour '' Icc i j := ⟨_,⟨by omega,by omega⟩,rfl⟩
      exact hw.tail (by simpa only [add_assoc] using C.gpsTour_adjacent (i+k)) ht
  simpa only [Nat.add_sub_of_le hij] using h (j-i) le_rfl


theorem gpsTour_edge (C : LatticeCycle) (j : Fin (C.order+1)) :
    C.gpsTour j.val=C.vertex j.castSucc ∧ C.gpsTour (j.val+1)=C.vertex j.succ := by
  constructor
  · unfold gpsTour;congr 1;apply Fin.ext;exact Nat.mod_eq_of_lt j.isLt
  · by_cases less : j.val+1<C.order+1
    · unfold gpsTour;congr 1;apply Fin.ext;exact Nat.mod_eq_of_lt less
    · have eq : j.val+1=C.order+1 := by have := j.isLt;omega
      rw [show j.succ=Fin.last (C.order+1) from Fin.ext eq,C.closes,eq]
      unfold gpsTour;congr 1;apply Fin.ext;exact Nat.mod_self _

theorem gpsTour_incident {C : LatticeCycle} {k : ℕ} (hk : k<C.order+1) {x z : Site} (kx : C.gpsTour k=x)
    (e : (x,z)∈C.edges ∨ (z,x)∈C.edges) :
    z=C.gpsTour (k+1) ∨ z=C.gpsTour (k+(C.order+1)-1) := by
  rcases e with e|e
  · obtain ⟨j,_,hj⟩:=Finset.mem_image.mp e
    have H := C.gpsTour_edge j
    have same := gpsTour_eq_of_same_period (k:=0) (Nat.zero_le j.val) (by simpa only [zero_add] using j.isLt)
      (Nat.zero_le k) (by simpa only [zero_add] using hk) ((H.1.trans (congrArg Prod.fst hj)).trans kx.symm)
    exact Or.inl (same ▸ (H.2.trans (congrArg Prod.snd hj)).symm)
  · obtain ⟨j,_,hj⟩:=Finset.mem_image.mp e
    have H := C.gpsTour_edge j
    have Z : z=C.gpsTour j.val := (H.1.trans (congrArg Prod.fst hj)).symm
    have eq : C.gpsTour (j.val+1)=C.gpsTour k := (H.2.trans (congrArg Prod.snd hj)).trans kx.symm
    right
    by_cases small : j.val+1<C.order+1
    · have h := gpsTour_eq_of_same_period (k:=0) (Nat.zero_le _) (by simpa only [zero_add] using small)
        (Nat.zero_le k) (by simpa only [zero_add] using hk) eq
      rw [show k+(C.order+1)-1=j.val+(C.order+1) by omega,C.gpsTour_period];exact Z
    · have large : j.val+1=C.order+1 := by have := j.isLt;omega
      have per := C.gpsTour_period 0
      rw [zero_add] at per
      have z := gpsTour_eq_of_same_period (k:=0) (Nat.zero_le 0) (by simp) (Nat.zero_le k)
        (by simpa only [zero_add] using hk) (per.symm.trans (large ▸ eq))
      rw [show k+(C.order+1)-1=j.val by omega];exact Z

theorem actual_cycle_fork {w : Config} {x : Site} {t : ℕ} (ht : 1≤t) (C : LatticeCycle)
    (memx : x∈C.vertices) (outside : (C.vertices ∩ (boxAround x t)ᶜ).Nonempty)
    (black : ∀z∈C.vertices,z∈boxAround x t → w z=false) :
    ∃a b, (∀z,(x,z)∈C.edges ∨ (z,x)∈C.edges → z=a ∨ z=b) ∧
      ∃ (A : GPSLocal.Ray w false x a t) (B : GPSLocal.Ray w false x b t),Disjoint A.region B.region := by
  obtain ⟨y,hyC,hy⟩ := outside
  obtain ⟨k,hk,hkX⟩ := (C.gpsTour_range x).mp memx
  obtain ⟨l₀,hl₀,hl₀Y⟩ := (C.gpsTour_range y).mp hyC
  let n := C.order+1
  have hkl : k≠l₀ := by
    rintro rfl; rw [hkX] at hl₀Y
    exact hy (hl₀Y ▸ (show x∈boxAround x t by simp [boxAround,latticeDist_self]))
  obtain ⟨l,hkl₁,hkl₂,hlY⟩ : ∃ l,k<l ∧ l<k+n ∧ C.gpsTour l=y := by
    by_cases h : k<l₀
    · exact ⟨l₀,h,by dsimp only [n];omega,hl₀Y⟩
    · exact ⟨l₀+n,by dsimp only [n];omega,by omega,(C.gpsTour_period l₀).trans hl₀Y⟩
  let I := Icc (k+1) l
  let J := Icc l (k+n-1)
  let a := C.gpsTour (k+1)
  let b := C.gpsTour (k+n-1)
  have he₁ : adjacent x a := by simpa only [a,hkX] using C.gpsTour_adjacent k
  have he₂ : adjacent x b := by
    have H := C.gpsTour_adjacent (k+n-1)
    rw [show k+n-1+1=k+n by dsimp only [n];omega,C.gpsTour_period,hkX] at H
    exact adjacent_symm H
  have hw₁ : Walk (C.gpsTour '' I) a y := by simpa only [I,a,hlY] using C.gpsTour_walk_interval (show k+1≤l by omega)
  have hw₂ : Walk (C.gpsTour '' J) b y := by simpa only [J,b,hlY] using (C.gpsTour_walk_interval (show l≤k+n-1 by omega)).symm
  obtain ⟨u,hu,huW⟩ := walk_first_hit_radius_prefix hw₁ ((adjacent_latticeDist_le_one he₁).trans ht) hy
  obtain ⟨v,hv,hvW⟩ := walk_first_hit_radius_prefix hw₂ ((adjacent_latticeDist_le_one he₂).trans ht) hy
  have off (j : ℕ) (lo : k<j) (hi : j<k+n) : C.gpsTour j≠x := by
    intro eq
    have same := gpsTour_eq_of_same_period (k:=k) lo.le hi le_rfl (show k<k+(C.order+1) by omega) (eq.trans hkX.symm)
    omega
  have goodI : ∀z∈((C.gpsTour '' I) ∩ boxAround x t),z≠x ∧ w z=false ∧ z∈boxAround x t := by
    rintro _ ⟨⟨j,hj,rfl⟩,hz⟩
    exact ⟨off j (by have := hj.1;omega) (hj.2.trans_lt hkl₂),black _ (C.gpsTour_mem _) hz,hz⟩
  have goodJ : ∀z∈((C.gpsTour '' J) ∩ boxAround x t),z≠x ∧ w z=false ∧ z∈boxAround x t := by
    rintro _ ⟨⟨j,hj,rfl⟩,hz⟩
    exact ⟨off j (hkl₁.trans_le hj.1) (by have := hj.2;dsimp only [n] at *;omega),black _ (C.gpsTour_mem _) hz,hz⟩
  refine ⟨a,b,fun _ e => gpsTour_incident hk hkX e,⟨_,u,goodI,hu,huW⟩,⟨_,v,goodJ,hv,hvW⟩,?_⟩
  refine Set.disjoint_left.mpr ?_
  rintro w ⟨⟨i,hi,hiw⟩,hw⟩ ⟨⟨j,hj,hjw⟩,_⟩
  have he := gpsTour_eq_of_same_period (k:=k) ((Nat.le_succ k).trans hi.1) (hi.2.trans_lt hkl₂)
    (hkl₁.le.trans hj.1) (hj.2.trans_lt (by dsimp only [n];omega)) (hiw.trans hjw.symm)
  have same : i=l := by have := hi.2;have := hj.1;omega
  rw [same,hlY] at hiw
  exact hy (hiw.symm ▸ hw)
#print axioms actual_cycle_fork
end LatticeCycle
end KiwiLean.R404.Triangular
