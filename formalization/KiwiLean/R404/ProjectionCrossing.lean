import KiwiLean.R404.ProjectionBK

/-! # The three-projection alternative on an actual open crossing

On a simple open path, disjoint time intervals give disjoint site
witnesses. Thus BK controls the exceptional paths that have nearly
equal spans in all three lattice directions at every first visit.
-/

namespace KiwiLean.R404.Triangular.OrdinaryArms.RectangleBlock.Projection

open Set MeasureTheory

private theorem between {a b : Site} (p : latticeWalkGraph.Walk a b) {i j : ℕ}
    (hi : i ≤ p.length) (hj : j ≤ p.length) :
    Walk (p.getVert '' Icc (min i j) (max i j)) (p.getVert i) (p.getVert j) := by
  rcases le_total i j with h|h
  · rw [min_eq_left h,max_eq_right h]
    exact Pivotal.walk_interval p h hj
  · rw [min_eq_right h,max_eq_left h]
    exact (Pivotal.walk_interval p h hi).symm

private theorem occurrences {a b : Site} {ω : Config} {U : Set Site}
    (p : latticeWalkGraph.Walk a b) (simple : p.IsPath)
    (inside : ∀ z ∈ p.support, z ∈ openSites ω ∩ U)
    {L : ℤ} (s : Sweep L) (last : s.t L ≤ p.length)
    (ys : ∀ i, s.y i = (p.getVert i).2)
    (zs : ∀ i, s.z i = (p.getVert i).1 + (p.getVert i).2 - a.1)
    {r : ℤ} {k : ℕ} (many : s.Excursions k r) :
    ω ∈ repeatedColorOccurrence (largeWalk U r) k := by
  obtain ⟨x,d,hx,hd,xk,moves⟩ := many
  let t (i : ℕ) := s.t (x + (i : ℤ)*d)
  have index (i : ℕ) (hi : i ≤ k) : 0 ≤ x + (i : ℤ)*d ∧ x + (i : ℤ)*d ≤ L := by
    have lo := mul_nonneg (Int.natCast_nonneg i) hd.le
    have up := mul_le_mul_of_nonneg_right (by omega : (i : ℤ) ≤ k) hd.le
    omega
  have ord {i j : ℕ} (ij : i ≤ j) (jk : j ≤ k) : t i ≤ t j :=
    s.ordered (index i (ij.trans jk)).1
      (add_le_add_right (mul_le_mul_of_nonneg_right (by omega : (i : ℤ) ≤ j) hd.le) _)
      (index j jk).2
  have len {i : ℕ} (hi : i ≤ k) : t i ≤ p.length :=
    (s.ordered (index i hi).1 (index i hi).2 le_rfl).trans last
  let W (i : Fin k) := p.getVert '' Ioc (t i.val) (t (i.val+1))
  have sep {i j : Fin k} (h : i < j) : Disjoint (W i) (W j) := by
    apply Set.disjoint_left.mpr
    rintro z ⟨m,⟨_,hm⟩,em⟩ ⟨n,⟨hn,en⟩,en'⟩
    have eq := simple.getVert_injOn (hm.trans (len i.isLt))
      (en.trans (len j.isLt)) (em.trans en'.symm)
    have ij : t (i.val+1) ≤ t j.val := ord h j.isLt.le
    omega
  refine ⟨W,fun i j h => (lt_or_gt_of_ne h).elim sep (fun h => (sep h).symm),?_⟩
  intro i ν agree
  have move := moves i.val i.isLt
  rw [show x + (i.val : ℤ)*d + d = x + ((i.val+1 : ℕ) : ℤ)*d by push_cast; ring] at move
  change ¬(Calm s.y (t i.val) (t (i.val+1)) r ∧ Calm s.z (t i.val) (t (i.val+1)) r) at move
  by_contra fail
  have close (m n : ℕ) (am : t i.val < m) (mb : m ≤ t (i.val+1))
      (an : t i.val < n) (nb : n ≤ t (i.val+1)) :
      s.y m - s.y n < r ∧ s.z m - s.z n < r := by
    have walk : Walk (openSites ν ∩ U) (p.getVert m) (p.getVert n) := by
      apply (between p (mb.trans (len i.isLt)) (nb.trans (len i.isLt))).mono
      rintro z ⟨j,⟨jl,ju⟩,rfl⟩
      have mem : p.getVert j ∈ W i := ⟨j,⟨by omega,by omega⟩,rfl⟩
      have site := inside _ (p.getVert_mem_support j)
      exact ⟨(agree mem).trans site.1,site.2⟩
    have no : ¬(r ≤ 2*|(p.getVert m).1 - (p.getVert n).1| ∨
        r ≤ 2*|(p.getVert m).2 - (p.getVert n).2|) :=
      fun far => fail ⟨_,_,walk,far⟩
    have xle := le_abs_self ((p.getVert m).1 - (p.getVert n).1)
    have yle := le_abs_self ((p.getVert m).2 - (p.getVert n).2)
    have y0 := abs_nonneg ((p.getVert m).2 - (p.getVert n).2)
    rw [ys,ys,zs,zs]
    omega
  exact move ⟨fun m n a b c d => (close m n a b c d).1,
    fun m n a b c d => (close m n a b c d).2⟩

/-- A walk whose displacement along f exceeds the width of its
confining g-strip by more than e. -/
def gapWalk (U : Set Site) (e : ℤ) (f g : Site → ℤ) : Set Config :=
  {ω | ∃ (a b : Site) (l h : ℤ), l ≤ h ∧ h - l + e < |f b - f a| ∧
    Walk ((openSites ω ∩ U) ∩ {z | l ≤ g z ∧ g z ≤ h}) a b}

def diagonal (z : Site) := z.1 + z.2

def tilted (U : Set Site) (e : ℤ) : Set Config :=
  (gapWalk U e Prod.fst Prod.snd ∪ gapWalk U e Prod.snd Prod.fst) ∪
  (gapWalk U e Prod.fst diagonal ∪ gapWalk U e diagonal Prod.fst)

private theorem tracked {a b : Site} {ω : Config} {U : Set Site} {n : ℕ} {k e : ℤ}
    (p : latticeWalkGraph.Walk a b) (inside : ∀ z ∈ p.support, z ∈ openSites ω ∩ U)
    (atStop : (p.getVert n).1 = a.1 + k)
    (band : ∀ i ≤ n, a.1 ≤ (p.getVert i).1 ∧ (p.getVert i).1 ≤ a.1 + k)
    (len : n ≤ p.length) (f : Site → ℤ)
    (no : ω ∉ gapWalk U e Prod.fst f ∪ gapWalk U e f Prod.fst) :
    |span (fun i => f (p.getVert i)) n - k| ≤ e := by
  let u := fun i => f (p.getVert i)
  have zero := band 0 (Nat.zero_le _)
  have extent := bounds u (le_rfl : n ≤ n)
  change |high u n - low u n - k| ≤ e
  apply abs_le.mpr
  constructor
  · by_contra! h
    apply no
    left
    have path := Pivotal.walk_interval p (Nat.zero_le n) len
    rw [p.getVert_zero] at path
    refine ⟨a,p.getVert n,low u n,high u n,by omega,?_,path.mono ?_⟩
    · exact lt_of_lt_of_le (by omega) (le_abs_self _)
    · rintro z ⟨i,hi,rfl⟩
      exact ⟨inside _ (p.getVert_mem_support i),bounds u hi.2⟩
  · by_contra! h
    apply no
    right
    obtain ⟨i,hi,I⟩ := low_attained u n
    obtain ⟨j,hj,J⟩ := high_attained u n
    refine ⟨p.getVert i,p.getVert j,a.1,a.1+k,by omega,?_,
      (between p (hi.trans len) (hj.trans len)).mono ?_⟩
    · change a.1 + k - a.1 + e < |u j - u i|
      exact lt_of_lt_of_le (by omega) (le_abs_self _)
    · rintro z ⟨m,⟨_,hu⟩,rfl⟩
      exact ⟨inside _ (p.getVert_mem_support m),band m (by omega)⟩

private theorem first_visit {a b : Site} (p : latticeWalkGraph.Walk a b)
    {L : ℤ} (endpt : b.1 = a.1 + L) :
    ∃ t : ℤ → ℕ, (∀ k : ℤ, 0 ≤ k → k ≤ L → t k ≤ p.length ∧
      (p.getVert (t k)).1 = a.1 + k ∧ ∀ j ≤ t k, (p.getVert j).1 ≤ a.1 + k) ∧
      ∀ i j : ℤ, 0 ≤ i → i ≤ j → j ≤ L → t i ≤ t j := by
  let A (k : ℤ) := {i : ℕ | a.1 + k ≤ (p.getVert i).1}
  let t (k : ℤ) := sInf (A k)
  have last {k : ℤ} (hk : k ≤ L) : p.length ∈ A k := by
    change a.1 + k ≤ (p.getVert p.length).1
    rw [p.getVert_length,endpt]
    omega
  have reaches {k : ℤ} (hk : k ≤ L) : a.1 + k ≤ (p.getVert (t k)).1 :=
    Nat.sInf_mem (show (A k).Nonempty from ⟨_,last hk⟩)
  refine ⟨t,?_,?_⟩
  · intro k kp hk
    have len : t k ≤ p.length := Nat.sInf_le (last hk)
    have below (i : ℕ) (hi : i < t k) : (p.getVert i).1 < a.1 + k := by
      by_contra! h
      exact hi.not_ge (Nat.sInf_le (show i ∈ A k from h))
    have atMost : (p.getVert (t k)).1 ≤ a.1 + k := by
      cases eq : t k with
      | zero => rw [p.getVert_zero]; omega
      | succ i =>
        have step := adjacent_first_le_add_one (p.adj_getVert_succ (by omega : i < p.length))
        have := below i (by omega)
        omega
    refine ⟨len,le_antisymm atMost (reaches hk),?_⟩
    intro i hi
    rcases lt_or_eq_of_le hi with h|rfl
    · exact (below i h).le
    · exact atMost
  · intro i j _ ij jl
    exact Nat.sInf_le (show t j ∈ A i from (add_le_add_right ij a.1).trans (reaches jl))

private theorem shift_span (u : ℕ → ℤ) (c : ℤ) (n : ℕ) :
    span (fun i => u i - c) n = span u n := by
  let v := fun i => u i - c
  have le (f g : ℕ → ℤ) (d : ℤ) (eq : ∀ i, f i = g i - d) : span f n ≤ span g n := by
    obtain ⟨i,hi,I⟩ := low_attained f n
    obtain ⟨j,hj,J⟩ := high_attained f n
    rw [span,span,I,J,eq,eq]
    have := bounds g hi
    have := bounds g hj
    omega
  exact le_antisymm (le v u c (fun _ => rfl)) (le u v (-c) (by intro i; unfold v; omega))

/-- Every crossing either contains a long-direction crossing in one
of four orientations or has disjoint witnesses at one of two scales. -/
theorem projection_cover {n h M K : ℕ} {R r e : ℤ}
    (ep : 0 < e) (er : e ≤ r) (rR : 16*r ≤ R)
    (fine : (K : ℤ)*(3*e) ≤ r) (coarse : (M : ℤ)*(16*r) ≤ R)
    (room : 3*R ≤ (n : ℤ) - 2) :
    core 0 0 n h ⊆ tilted (strictBox 0 0 n h) e ∪
      (repeatedColorOccurrence (largeWalk (strictBox 0 0 n h) R) M ∪
       repeatedColorOccurrence (largeWalk (strictBox 0 0 n h) r) K) := by
  rintro ω ⟨a,b,ha,hb,P⟩
  by_cases hit : ω ∈ tilted (strictBox 0 0 n h) e
  · exact Or.inl hit
  right
  obtain ⟨p,simple,inside⟩ := Pivotal.exists_simple_walk P
  let L : ℤ := n - 2
  obtain ⟨t,stop,ord⟩ := first_visit p (L := L) (by unfold L; omega)
  let s : Sweep L := {
    y := fun i => (p.getVert i).2
    z := fun i => diagonal (p.getVert i) - a.1
    t := t
    ordered := fun {i j} => ord i j
    column := by
      intro k kp hk
      have atStop := (stop k kp hk).2.1
      unfold diagonal
      omega }
  have bal : s.Balanced e := by
    intro k kp hk
    obtain ⟨len,atStop,le⟩ := stop k kp hk
    have band (i : ℕ) (hi : i ≤ t k) :
        a.1 ≤ (p.getVert i).1 ∧ (p.getVert i).1 ≤ a.1 + k := by
      have lo : 0 < (p.getVert i).1 := (inside _ (p.getVert_mem_support i)).2.1
      exact ⟨by omega,le i hi⟩
    refine ⟨tracked p inside atStop band len Prod.snd (fun h => hit (Or.inl h)),?_⟩
    change |span (fun i => diagonal (p.getVert i) - a.1) (t k) - k| ≤ e
    rw [shift_span (fun i => diagonal (p.getVert i))]
    exact tracked p inside atStop band len diagonal (fun h => hit (Or.inr h))
  have last : s.t L ≤ p.length := (stop L (by unfold L; omega) le_rfl).1
  exact (s.many_excursions ep er rR fine coarse room bal).imp
    (occurrences p simple inside s last (fun _ => rfl) (fun _ => rfl))
    (occurrences p simple inside s last (fun _ => rfl) (fun _ => rfl))

theorem projection_bound (p : Set.Icc (0 : ℝ) 1) {n h M K : ℕ} {R r e : ℤ}
    (ep : 0 < e) (er : e ≤ r) (rR : 16*r ≤ R)
    (fine : (K : ℤ)*(3*e) ≤ r) (coarse : (M : ℤ)*(16*r) ≤ R)
    (room : 3*R ≤ (n : ℤ) - 2) :
    (siteLaw p).real (core 0 0 n h) ≤ (siteLaw p).real (tilted (strictBox 0 0 n h) e) +
      ((siteLaw p).real (largeWalk (strictBox 0 0 n h) R) ^ M +
       (siteLaw p).real (largeWalk (strictBox 0 0 n h) r) ^ K) := by
  refine (measureReal_mono (projection_cover ep er rR fine coarse room)).trans ?_
  refine (measureReal_union_le _ _).trans (add_le_add le_rfl ?_)
  exact (measureReal_union_le _ _).trans (add_le_add
    (largeWalk_bk p (finite_strict ..) R M) (largeWalk_bk p (finite_strict ..) r K))

#print axioms projection_cover
#print axioms projection_bound

end KiwiLean.R404.Triangular.OrdinaryArms.RectangleBlock.Projection
