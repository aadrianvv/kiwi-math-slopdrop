import KiwiLean.R404.TriangularShortcutClosedArms

/-! R404 SHORTCUTS §2. An actual simple unshortened detour with
two close visits yields four disjoint open arms and two disjoint
closed arms at the same scales. The indexed intervals are
constructed, not supplied to the theorem. -/

noncomputable section

open Set Relation Function SimpleGraph
open scoped Classical

namespace KiwiLean.R404.Triangular

structure ColorArmBundle (ι : Type*) (colors : ι → Set Site) (c : Site) (r t : ℕ) where
  region : ι → Set Site
  source : ι → Site
  target : ι → Site
  disjoint : Pairwise (Disjoint on region)
  colored : ∀ i, region i ⊆ colors i ∩ boxAround c t
  starts : ∀ i, source i ∈ boxAround c r
  ends : ∀ i, latticeDist c (target i) = t
  walk : ∀ i, Walk (region i) (source i) (target i)

abbrev SixArmColors (ω : Config) : Fin 4 ⊕ Fin 2 → Set Site :=
  Sum.elim (fun _ => openSites ω) (fun _ => {x | ω x = false})

def HasShortcutSixArms (ω : Config) (c : Site) (r t : ℕ) : Prop :=
  Nonempty (ColorArmBundle (Fin 4 ⊕ Fin 2) (SixArmColors ω) c r t)

private theorem getVert_walk_interval {a b : Site} (p : latticeWalkGraph.Walk a b)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) :
    Walk (p.getVert '' Icc i j) (p.getVert i) (p.getVert j) := by
  have h (k : ℕ) (hk : k ≤ j-i) : Walk (p.getVert '' Icc i j) (p.getVert i) (p.getVert (i+k)) := by
    induction k with
    | zero =>
      rw [add_zero]
      exact Walk.refl (show p.getVert i ∈ p.getVert '' Icc i j from ⟨i,⟨le_rfl,hij⟩,rfl⟩)
    | succ k ih =>
      have hw := ih (by omega)
      have ht : p.getVert (i+(k+1)) ∈ p.getVert '' Icc i j := ⟨_,⟨by omega,by omega⟩,rfl⟩
      exact hw.tail (by simpa only [add_assoc] using p.adj_getVert_succ (show i+k < p.length by omega)) ht
  simpa only [Nat.add_sub_of_le hij] using h (j-i) le_rfl

private theorem walk_getVert_interval_is_open {a b : Site} (p : latticeWalkGraph.Walk a b)
    {ω : Config} (hOpen : ∀ z ∈ p.support, z ∈ openSites ω)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) :
    Walk (openSites ω) (p.getVert i) (p.getVert j) :=
  (getVert_walk_interval p hij hj).mono (by rintro _ ⟨k,_,rfl⟩; exact hOpen _ (p.getVert_mem_support k))

private theorem exists_open_prefix_leaving_small_box {ω : Config} {c x y : Site} {r t T : ℕ}
    (hrt : r ≤ t) (htT : t+1 ≤ T)
    (hx : x ∈ boxAround c r) (hy : y ∉ boxAround c t) (h : Walk (openSites ω) x y) :
    ∃ z ∉ boxAround c t, Walk (openSites ω ∩ boxAround c T) x z := by
  rcases h.stay_or_first_exit (show x ∈ boxAround c t from (show latticeDist c x ≤ r from hx).trans hrt) with
    hStay | ⟨u,v,hu,huv,hv,hov⟩
  · exact (hy (Walk.target_mem hStay).2).elim
  · have H : latticeDist c v ≤ t+1 := (latticeDist_triangle c u v).trans
      (Nat.add_le_add (show latticeDist c u ≤ t from (Walk.target_mem hu).2) (adjacent_latticeDist_le_one huv))
    have hw : Walk (openSites ω ∩ boxAround c T) x u :=
      hu.mono (inter_subset_inter Subset.rfl (fun z hz => (show latticeDist c z ≤ t from hz).trans (by omega)))
    exact ⟨v,hov,hw.tail huv ⟨hv,H.trans htT⟩⟩

private theorem four_open_arms_of_detour {ω : Config} {c a b : Site} {r t k m l : ℕ}
    (p : latticeWalkGraph.Walk a b) (hSimple : p.IsPath) (hOpen : ∀ z ∈ p.support, z ∈ openSites ω)
    (h₀ : 0 < k) (h₁ : k < m) (h₂ : m < l) (h₃ : l < p.length) (hrt : r+1 ≤ t)
    (hK : p.getVert k ∈ boxAround c r) (hL : p.getVert l ∈ boxAround c r)
    (hA : p.getVert 0 ∉ boxAround c t) (hB : p.getVert p.length ∉ boxAround c t)
    (hM : p.getVert m ∉ boxAround c t) :
    Nonempty (ColorArmBundle (Fin 4) (fun _ => openSites ω) c (r+1) t) := by
  let I : Fin 4 → Set ℕ := ![Icc 0 (k-1),Icc (k+1) m,Icc m (l-1),Icc (l+1) p.length]
  let a' : Fin 4 → Site := ![p.getVert (k-1),p.getVert (k+1),p.getVert (l-1),p.getVert (l+1)]
  let b' : Fin 4 → Site := ![p.getVert 0,p.getVert m,p.getVert m,p.getVert p.length]
  have hAK : adjacent (p.getVert k) (p.getVert (k-1)) := by
    have H := p.adj_getVert_succ (show k-1 < p.length by omega)
    rw [show k-1+1=k by omega] at H
    exact adjacent_symm H
  have hAL : adjacent (p.getVert l) (p.getVert (l-1)) := by
    have H := p.adj_getVert_succ (show l-1 < p.length by omega)
    rw [show l-1+1=l by omega] at H
    exact adjacent_symm H
  have hClose {u v : Site} (hu : u ∈ boxAround c r) (huv : adjacent u v) : v ∈ boxAround c (r+1) :=
    (latticeDist_triangle c u v).trans (Nat.add_le_add hu (adjacent_latticeDist_le_one huv))
  have hNear (i : Fin 4) : a' i ∈ boxAround c (r+1) := by
    fin_cases i
    · exact hClose hK hAK
    · exact hClose hK (p.adj_getVert_succ (by omega))
    · exact hClose hL hAL
    · exact hClose hL (p.adj_getVert_succ h₃)
  have hFar (i : Fin 4) : b' i ∉ boxAround c t := by
    fin_cases i
    · exact hA
    · exact hM
    · exact hM
    · exact hB
  have hWalk (i : Fin 4) : Walk (p.getVert '' I i) (a' i) (b' i) := by
    fin_cases i
    · exact (getVert_walk_interval p (Nat.zero_le (k-1)) (by omega)).symm
    · exact getVert_walk_interval p (by omega) (by omega)
    · exact (getVert_walk_interval p (by omega) (by omega)).symm
    · exact getVert_walk_interval p (by omega) le_rfl
  have hClip (i : Fin 4) : ∃ z, latticeDist c z = t ∧
      Walk ((p.getVert '' I i) ∩ boxAround c t) (a' i) z :=
    walk_first_hit_radius_prefix (hWalk i) ((show latticeDist c (a' i) ≤ r+1 from hNear i).trans hrt) (hFar i)
  choose end' hEnd hWalk' using hClip
  have hLen (i : Fin 4) {s : ℕ} (hs : s ∈ I i) : s ≤ p.length := by
    fin_cases i <;> simp [I] at hs <;> omega
  have hOverlap {i j : Fin 4} (hij : i ≠ j) {s : ℕ} (hs : s ∈ I i) (hs' : s ∈ I j) : s = m := by
    fin_cases i <;> fin_cases j <;> simp [I] at hs hs' hij <;> omega
  refine ⟨⟨fun i => (p.getVert '' I i) ∩ boxAround c t,a',end',?_,?_,hNear,hEnd,hWalk'⟩⟩
  · intro i j hij
    refine Set.disjoint_left.mpr ?_
    rintro u ⟨⟨s,hs,rfl⟩,hu⟩ ⟨⟨s',hs',he⟩,_⟩
    have hh := hSimple.getVert_injOn (hLen j hs') (hLen i hs) he
    subst s'
    exact hM ((hOverlap hij hs hs') ▸ hu)
  · intro i u
    rintro ⟨⟨s,_,rfl⟩,hu⟩
    exact ⟨hOpen _ (p.getVert_mem_support s),hu⟩

private theorem addClosedArms {ω : Config} {c : Site} {r t : ℕ}
    (A : ColorArmBundle (Fin 4) (fun _ => openSites ω) c r t)
    (h : TwoClosedArms ω c r t) : HasShortcutSixArms ω c r t := by
  obtain ⟨U,V,a,b,u,v,hDis,hU,hV,ha,hb,hu,hv,haw,hbw⟩ := h
  let U' : Fin 2 → Set Site := ![U,V]
  let a' : Fin 2 → Site := ![a,b]
  let u' : Fin 2 → Site := ![u,v]
  have hU' (i : Fin 2) : U' i ⊆ {x | ω x = false} ∩ boxAround c t := by
    fin_cases i
    · exact hU
    · exact hV
  refine ⟨⟨Sum.elim A.region U',Sum.elim A.source a',Sum.elim A.target u',?_,?_,?_,?_,?_⟩⟩
  · rintro (i|i) (j|j) hij
    · exact A.disjoint (fun h => hij (congrArg Sum.inl h))
    · exact Set.disjoint_left.mpr fun x hx hx' => Bool.false_ne_true
        (((hU' j hx').1).symm.trans (A.colored i hx).1)
    · exact Set.disjoint_left.mpr fun x hx hx' => Bool.false_ne_true
        (((hU' i hx).1).symm.trans (A.colored j hx').1)
    · have h' : i ≠ j := fun e => hij (congrArg Sum.inr e)
      fin_cases i <;> fin_cases j
      · exact (h' rfl).elim
      · exact hDis
      · exact hDis.symm
      · exact (h' rfl).elim
  · rintro (i|i)
    · exact A.colored i
    · exact hU' i
  · rintro (i|i)
    · exact A.starts i
    · fin_cases i
      · exact ha
      · exact hb
  · rintro (i|i)
    · exact A.ends i
    · fin_cases i
      · exact hu
      · exact hv
  · rintro (i|i)
    · exact A.walk i
    · fin_cases i
      · exact haw
      · exact hbw

theorem sixArms_of_unshortened_detour {ω : Config} {c a b : Site} {r t T k m l : ℕ}
    (p : latticeWalkGraph.Walk a b) (hSimple : p.IsPath) (hOpen : ∀ z ∈ p.support, z ∈ openSites ω)
    (h₀ : 0 < k) (h₁ : k < m) (h₂ : m < l) (h₃ : l < p.length)
    (hrt : r+1 ≤ t) (htT : t+1 ≤ T)
    (hK : p.getVert k ∈ boxAround c r) (hL : p.getVert l ∈ boxAround c r)
    (hA : p.getVert 0 ∉ boxAround c t) (hB : p.getVert p.length ∉ boxAround c t)
    (hM : p.getVert m ∉ boxAround c t)
    (hNo : ¬Walk (openSites ω ∩ boxAround c T) (p.getVert k) (p.getVert l)) :
    HasShortcutSixArms ω c (r+1) t := by
  obtain ⟨A⟩ := four_open_arms_of_detour p hSimple hOpen h₀ h₁ h₂ h₃ hrt hK hL hA hB hM
  have hwK : Walk (openSites ω) (p.getVert k) (p.getVert 0) :=
    (walk_getVert_interval_is_open p hOpen (Nat.zero_le k) (by omega)).symm
  have hwL : Walk (openSites ω) (p.getVert l) (p.getVert p.length) :=
    walk_getVert_interval_is_open p hOpen h₃.le le_rfl
  obtain ⟨x,hx,hwX⟩ := exists_open_prefix_leaving_small_box (show r ≤ t by omega) htT hK hA hwK
  obtain ⟨y,hy,hwY⟩ := exists_open_prefix_leaving_small_box (show r ≤ t by omega) htT hL hB hwL
  exact addClosedArms A (twoClosedArms_of_no_shortcut hrt (by omega) hK hL hwX hwY hx hy hNo)

#print axioms sixArms_of_unshortened_detour

end KiwiLean.R404.Triangular
