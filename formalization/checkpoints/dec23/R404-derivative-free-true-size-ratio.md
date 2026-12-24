# R404 · derivative-free relative central limit for genuine cluster-size probabilities

Lean 4.35.0 strict native replay: `lean -j1 -DwarningAsError=true --error=hasSorry --stdin`, exit 0. No local Fourier estimate, first mass difference, scaling limit, or positive fixed-size law is assumed. The only remaining hypothesis in the final central conclusion is an ordinary two-sided power bound on the actual critical **finite** cluster-volume tail (any positive exponent works); in the intended application the exponent is 5/91. This receipt does not assert that this numerical asymptotic or the ranked full profile has itself been closed.

- `dyadic_size_allocation`, `quasipolynomial_floor`: finite intrinsic animal gluing plus a polynomial-size atom somewhere per multiplicative size block gives the all-n lower `exp(-K log(n)^2)`. Uses at most a fixed number of summands at each dyadic scale; no pointwise smoothness.
- `finite_entropy_ratio`, `entropy_ratio_limit`: at any genuine probability parameter p in the central subwindow, finite error for q_p(n)/q_c(n) once q_c(n)≥exp(-h). The finite bound is exp(100 sqrt(n h) |2p-1|)-1 + 2 exp(-19 h) when 2≤h≤n/4 and sqrt(n h)|2p-1|≤1. This is native for literal full-plane cluster masses, not an abstract tilted measure.
- `quasi_floor_from_finite_tail`, `true_central_of_two_sided_tail`: for |2p_n-1| sqrt(n) log(n)→0 the true ratio →1. Pointwise positivity is proved, not inserted. The two-sided ordinary finite tail is an explicit hypothesis, unlike the independent narrower O(1/n) finite bound.

Sources: 7aa39bc32efced5c026bb01b123dc54c7577bcbf (list allocation and lower bound), 3733d8433d50b44f78f54752a0ac55c94ee1edfb (entropy inequalities), 69e47561d559d1fe13a693f108ef4636fe0562a6 (literal tail join). The older gluing/full-plane atom sources are in 9335995d65a6b864a1b95020ee32324783a19701. The sharper scale sqrt(n log n) still needs pointwise smoothness or an independently certified polynomial lower floor; it is not asserted here from the two-sided tail alone.

## Native receipt
Exact source SHA256 with trailing newline: `c7862eb371826f6605021a221f05a15ccb72c05cc8c5c40baabfd4ef66be5ad7`.
```text
'KiwiLean.R404.Triangular.AnimalJoin.touching' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.AnimalJoin.unique_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.AnimalJoin.encode_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.AnimalJoin.boundary_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.AnimalJoin.cluster_supermultiplicative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.central_ratio_of_polynomial_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.positive_exact_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.central_unregularized_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.central_unregularized_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.IntervalSmoothing.interval_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.IntervalSmoothing.bounded_allocation' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.IntervalSmoothing.eventual_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.finite_size_positive_in_every_block' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.critical_polynomial_from_tail_and_first_difference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.true_central_of_tail_and_first_difference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.IntervalSmoothing.dyadic_size_allocation' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.IntervalSmoothing.quasipolynomial_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.finite_entropy_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.entropy_ratio_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.quasi_floor_from_finite_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.true_central_of_two_sided_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
```

```lean
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import KiwiLean.R404.GridDifferences
import KiwiLean.R404.Dec23AnimalCentral
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Analysis.Normed.Ring.InfiniteSum
noncomputable section
open Set Relation Function
open scoped Classical
namespace KiwiLean.R404.Triangular
theorem adjacent_add_left_iff (z x y : Site) : adjacent (z+x) (z+y) ↔ adjacent x y := by
  have h₁ : (z.1+y.1)-(z.1+x.1) = y.1-x.1 := by ring
  have h₂ : (z.2+y.2)-(z.2+x.2) = y.2-x.2 := by ring
  have h₃ : (z.1+y.1)+(z.2+y.2) = (z.1+x.1)+(z.2+x.2) ↔
      y.1+y.2 = x.1+x.2 := by omega
  change ((|(z.1+y.1)-(z.1+x.1)| = 1 ∧ z.2+y.2 = z.2+x.2) ∨
    (z.1+y.1 = z.1+x.1 ∧ |(z.2+y.2)-(z.2+x.2)| = 1) ∨
    ((z.1+y.1)+(z.2+y.2) = (z.1+x.1)+(z.2+x.2) ∧ |(z.1+y.1)-(z.1+x.1)| = 1)) ↔ adjacent x y
  simp only [h₁,h₂,h₃,add_left_cancel_iff,adjacent]

theorem latticeDist_add_left (z x y : Site) : latticeDist (z+x) (z+y) = latticeDist x y :=
  congrArg siteRadius (by abel : (z+y)-(z+x) = y-x)

theorem Walk.add_left {U V : Set Site} {x y : Site} (h : Walk U x y) (z : Site)
    (hUV : ∀ u ∈ U, z+u ∈ V) : Walk V (z+x) (z+y) := by
  refine ⟨hUV x h.1,?_⟩
  exact ReflTransGen.lift (fun u => z+u)
    (fun a b he => ⟨(adjacent_add_left_iff z a b).mpr he.1,hUV b he.2⟩) x y h.2



end KiwiLean.R404.Triangular
end
/-! Join real finite triangular-lattice animals at adjacent extreme-column
sites. No occupied sites overlap. The marked joined animal recovers its
two inputs, with precisely m possible marks in the translated right side. -/
noncomputable section
open Set Function MeasureTheory
open scoped Classical
namespace KiwiLean.R404.Triangular.AnimalJoin

variable {n m : ℕ}

def shift (z : Site) (S : Finset Site) : Finset Site := S.map (Equiv.addLeft z).toEmbedding

theorem mem_shift {z x : Site} {S : Finset Site} : x∈shift z S ↔ ∃ u∈S,z+u=x := by
  simp only [shift,Finset.mem_map,Equiv.toEmbedding_apply]
  rfl

theorem shift_card (z : Site) (S : Finset Site) : (shift z S).card=S.card := Finset.card_map _

def east (a : Animal n) : Site := Classical.choose
  (Finset.exists_max_image a.val Prod.fst ⟨0,a.property.2.1⟩)

def west (a : Animal n) : Site := Classical.choose
  (Finset.exists_min_image a.val Prod.fst ⟨0,a.property.2.1⟩)

theorem east_spec (a : Animal n) : east a∈a.val ∧ ∀ x∈a.val,x.1≤(east a).1 :=
  Classical.choose_spec (Finset.exists_max_image a.val Prod.fst ⟨0,a.property.2.1⟩)

theorem west_spec (a : Animal n) : west a∈a.val ∧ ∀ x∈a.val,(west a).1≤x.1 :=
  Classical.choose_spec (Finset.exists_min_image a.val Prod.fst ⟨0,a.property.2.1⟩)

def offset (a : Animal n) (b : Animal m) : Site := east a+(1,0)-west b

def right (a : Animal n) (b : Animal m) : Finset Site := shift (offset a b) b.val

def joined (a : Animal n) (b : Animal m) : Finset Site := a.val∪right a b

theorem separated (a : Animal n) (b : Animal m) :
    ∀ x∈a.val,∀ y∈right a b,x.1<y.1 := by
  intro x hx y hy
  obtain ⟨v,hv,rfl⟩ := mem_shift.mp hy
  have le := (east_spec a).2 x hx
  have ge := (west_spec b).2 v hv
  change x.1 < ((east a).1+1-(west b).1)+v.1
  omega

theorem disjoint (a : Animal n) (b : Animal m) : Disjoint a.val (right a b) :=
  Finset.disjoint_left.mpr fun x hx h => (lt_irrefl (x.1)) (separated a b x hx x h)

theorem right_card (a : Animal n) (b : Animal m) : (right a b).card=m :=
  (shift_card _ _).trans b.property.1

theorem join_card (a : Animal n) (b : Animal m) : (joined a b).card=n+m := by
  rw [joined,Finset.card_union_of_disjoint (disjoint a b),a.property.1,right_card]

theorem touching (a : Animal n) (b : Animal m) : adjacent (east a) (offset a b+west b) := by
  rw [offset,sub_add_cancel]
  left
  exact ⟨by change |(east a).1+1-(east a).1|=1; simp,by simp⟩

theorem connected (a : Animal n) (b : Animal m) :
    ∀ z∈joined a b, Walk (joined a b : Set Site) 0 z := by
  have left (z : Site) (hz : z∈a.val) : Walk (joined a b : Set Site) 0 z :=
    (a.property.2.2 z hz).mono (fun _ hx => Finset.mem_union_left _ hx)
  have incl (z : Site) (hz : z∈b.val) : offset a b+z∈joined a b :=
    Finset.mem_union_right _ (mem_shift.mpr ⟨z,hz,rfl⟩)
  intro z hz
  rcases Finset.mem_union.mp hz with h|h
  · exact left _ h
  · obtain ⟨v,hv,rfl⟩ := mem_shift.mp h
    have bridge := (left _ (east_spec a).1).tail (touching a b) (incl _ (west_spec b).1)
    have walk := ((b.property.2.2 _ (west_spec b).1).symm.trans (b.property.2.2 _ hv)).add_left
      (offset a b) (V:=(joined a b : Set Site)) incl
    exact bridge.trans walk

def animal (a : Animal n) (b : Animal m) : Animal (n+m) :=
  ⟨joined a b,join_card a b,Finset.mem_union_left _ a.property.2.1,connected a b⟩

/-- The cardinality on one side determines the cut as a partition of
the occupied sites; no assumption on empty columns is required. -/
theorem unique_cut {L R L' R' : Finset Site}
    (eq : L∪R=L'∪R') (count : L.card=L'.card)
    (sep : ∀ l∈L,∀ r∈R,l.1<r.1) (sep' : ∀ l∈L',∀ r∈R',l.1<r.1) :
    L=L' ∧ R=R' := by
  have sub : L⊆L' := by
    intro x hx
    by_contra xout
    have mem : x∈L'∪R' := eq ▸ Finset.mem_union_left R hx
    have xr := (Finset.mem_union.mp mem).resolve_left xout
    have fail : ¬L'⊆L := fun h =>
      xout ((Finset.eq_of_subset_of_card_le h count.le) ▸ hx)
    obtain ⟨y,hy,yo⟩ := Finset.not_subset.mp fail
    have mem' : y∈L∪R := eq.symm ▸ Finset.mem_union_left R' hy
    have yr := (Finset.mem_union.mp mem').resolve_left yo
    exact (lt_asymm (sep x hx y yr)) (sep' y hy x xr)
  have same := Finset.eq_of_subset_of_card_le sub count.ge
  subst L'
  refine ⟨rfl,Finset.ext fun x => ⟨?_,?_⟩⟩
  · intro hx
    have h : x∈L∪R' := eq ▸ Finset.mem_union_right L hx
    exact (Finset.mem_union.mp h).resolve_left fun bad => (lt_irrefl _) (sep x bad x hx)
  · intro hx
    have h : x∈L∪R := eq.symm ▸ Finset.mem_union_right L hx
    exact (Finset.mem_union.mp h).resolve_left fun bad => (lt_irrefl _) (sep' x bad x hx)

def index (S : Finset Site) (m : ℕ) (size : S.card=m) : S ≃ Fin m :=
  Fintype.equivFinOfCardEq (by simpa using size)

def mark (a : Animal n) (b : Animal m) : Fin m :=
  index (right a b) m (right_card a b) ⟨offset a b,
    mem_shift.mpr ⟨0,b.property.2.1,add_zero _⟩⟩

def encode (p : Animal n × Animal m) : Animal (n+m) × Fin m :=
  (animal p.1 p.2,mark p.1 p.2)

private theorem marked_offset_eq {a a' : Animal n} {b b' : Animal m}
    (same : right a b=right a' b') (marks : mark a b=mark a' b') :
    offset a b=offset a' b' := by
  let S:=right a b
  let z:S:=⟨offset a b,mem_shift.mpr ⟨0,b.property.2.1,add_zero _⟩⟩
  have consistency (S T : Finset Site) (st : S=T) (s:S) (t:T)
      (hS:S.card=m) (hT:T.card=m) (eq : (index S m hS) s=(index T m hT) t) :
      s.val=t.val := by
    subst T
    exact congrArg Subtype.val ((index S m hS).injective eq)
  exact consistency _ _ same z ⟨offset a' b',mem_shift.mpr ⟨0,b'.property.2.1,add_zero _⟩⟩
    (right_card a b) (right_card a' b') marks

theorem encode_injective : Injective (encode (n:=n) (m:=m)) := by
  rintro ⟨a,b⟩ ⟨a',b'⟩ h
  have unions : joined a b=joined a' b' := congrArg (fun p : Animal (n+m) × Fin m => p.1.val) h
  obtain ⟨left,right⟩ := unique_cut unions (a.property.1.trans a'.property.1.symm)
    (separated a b) (separated a' b')
  have offs := marked_offset_eq right (congrArg Prod.snd h)
  have backs : b.val=b'.val := by
    ext x
    have test (u x : Site) (S : Finset Site) : u+x∈shift u S ↔ x∈S := by
      rw [mem_shift]
      constructor
      · rintro ⟨y,hy,e⟩
        exact add_left_cancel e ▸ hy
      · exact fun hx => ⟨x,hx,rfl⟩
    change shift (offset a b) b.val=shift (offset a' b') b'.val at right
    rw [←offs] at right
    rw [← test (offset a b) x b.val,right,test]
  exact Prod.ext (Subtype.ext left) (Subtype.ext backs)

#print axioms touching
#print axioms unique_cut
#print axioms encode_injective
end KiwiLean.R404.Triangular.AnimalJoin
end
/-! A true cluster-probability gluing inequality for lattice animals.
The only loss is the m possible roots of the translated right animal.
The likelihood calculation includes p=0 and p=1. -/
noncomputable section
open Set MeasureTheory Function
open scoped Classical ENNReal
namespace KiwiLean.R404.Triangular.AnimalJoin

variable {n m : ℕ}

theorem boundary_subset (a : Animal n) (b : Animal m) :
    animalBoundary (joined a b) ⊆ animalBoundary a.val ∪ shift (offset a b) (animalBoundary b.val) := by
  intro z hz
  obtain ⟨⟨x,hx,xz⟩,outside⟩ := mem_animalBoundary.mp hz
  rcases Finset.mem_union.mp hx with left|right
  · exact Finset.mem_union_left _ <| mem_animalBoundary.mpr
      ⟨⟨x,left,xz⟩,fun h => outside (Finset.mem_union_left _ h)⟩
  · obtain ⟨v,hv,rfl⟩ := mem_shift.mp right
    let d:=offset a b
    have e : d+(-d+z)=z := add_neg_cancel_left _ _
    have step : adjacent v (-d+z) := (adjacent_add_left_iff d v _).mp (by rwa [e])
    have away : -d+z∉b.val := fun inside => outside (Finset.mem_union_right _ <|
      mem_shift.mpr ⟨-d+z,inside,e⟩)
    exact Finset.mem_union_right _ (mem_shift.mpr ⟨-d+z,mem_animalBoundary.mpr ⟨⟨v,hv,step⟩,away⟩,e⟩)

theorem boundary_card (a : Animal n) (b : Animal m) :
    (animalBoundary (joined a b)).card ≤ (animalBoundary a.val).card+(animalBoundary b.val).card := by
  apply (Finset.card_le_card (boundary_subset a b)).trans
  exact (Finset.card_union_le _ _).trans_eq (congrArg ((animalBoundary a.val).card+·) (shift_card _ _))

def weight (p : Icc (0:ℝ) 1) {n : ℕ} (a : Animal n) : ℝ :=
  (p:ℝ)^n*(1-(p:ℝ))^(animalBoundary a.val).card

theorem nonneg (p : Icc (0:ℝ) 1) {n : ℕ} (a : Animal n) : 0≤weight p a :=
  mul_nonneg (pow_nonneg p.2.1 _) (pow_nonneg (sub_nonneg.mpr p.2.2) _)

theorem weight_le (p : Icc (0:ℝ) 1) (a : Animal n) (b : Animal m) :
    weight p a * weight p b ≤ weight p (animal a b) := by
  have monot := pow_le_pow_of_le_one (sub_nonneg.mpr p.2.2) (sub_le_self 1 p.2.1)
    (boundary_card a b)
  calc weight p a * weight p b =
         (p:ℝ)^(n+m)*(1-(p:ℝ))^((animalBoundary a.val).card+(animalBoundary b.val).card) := by
           simp only [weight,pow_add]; ring
       _ ≤ weight p (animal a b) := mul_le_mul_of_nonneg_left monot (pow_nonneg p.2.1 _)

private theorem sums (p : Icc (0:ℝ) 1) {n : ℕ} (hn : 0<n) :
    HasSum (weight p (n:=n)) (fullVolumeMass p n) := hasSum_animal_size_law p hn

theorem cluster_supermultiplicative (p : Icc (0:ℝ) 1) {n m : ℕ} (hn : 0<n) (hm : 0<m) :
    fullVolumeMass p n * fullVolumeMass p m ≤ (m:ℝ)*fullVolumeMass p (n+m) := by
  let f : Animal n → ℝ := weight p
  let g : Animal m → ℝ := weight p
  let h : Animal (n+m) → ℝ := weight p
  let label : Fin m → ℝ := fun _ => 1
  let F : Animal n × Animal m → ℝ := fun x => f x.1*g x.2
  let H : Animal (n+m) × Fin m → ℝ := fun x => h x.1*label x.2
  have sf := (sums p hn).summable
  have sg := (sums p hm).summable
  have sh := (sums p ((by omega : 0<n+m))).summable
  have so : Summable label := (hasSum_fintype label).summable
  have sF : Summable F := sf.mul_of_nonneg sg (nonneg p) (nonneg p)
  have sH : Summable H := sh.mul_of_nonneg so (nonneg p) (fun _=>zero_le_one)
  have H0 : ∀u,0≤H u := fun u => by simp only [H,label,mul_one]; exact nonneg p _
  have inj := encode_injective (n:=n) (m:=m)
  have comp : Summable (H ∘ encode (n:=n) (m:=m)) := sH.comp_injective inj
  calc fullVolumeMass p n * fullVolumeMass p m
      = ∑' x, F x := by rw [←(sums p hn).tsum_eq,←(sums p hm).tsum_eq];exact sf.tsum_mul_tsum sg sF
    _ ≤ ∑' x, (H ∘ encode) x := sF.tsum_le_tsum (fun x => by
        simpa only [F,f,g,H,h,label,Function.comp_apply,encode,mul_one] using weight_le p x.1 x.2) comp
    _ ≤ ∑' x, H x := tsum_comp_le_tsum_of_inj sH H0 inj
    _ = (∑' u, h u)*(∑' l, label l) := (sh.tsum_mul_tsum so sH).symm
    _ = (m:ℝ)*fullVolumeMass p (n+m) := by
      simp only [h,label,tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
        (sums p ((by omega : 0<n+m))).tsum_eq,mul_comm]

#print axioms boundary_card
#print axioms cluster_supermultiplicative
end KiwiLean.R404.Triangular.AnimalJoin

end
/-! Genuine all-n relative control without any arm, tail, or lower mass
hypothesis on the rare-event scale n|p-1/2|→0. At the wider square-root
scale, a polynomial floor for the actual critical masses suffices. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped ENNReal Classical Topology
namespace KiwiLean.R404.Triangular
open KiwiLean.R398.Arm AnimalTilt

private theorem positive_singleton_mass (p : Icc (0:ℝ) 1) (p0:0<(p:ℝ)) (p1:(p:ℝ)<1) :
    0<fullVolumeMass p 1 := by
  let a : Animal 1 := ⟨{0},by simp,by simp,by
    intro x h
    obtain rfl : x=0 := by simpa using h
    exact Walk.refl (by simp)⟩
  have prob := animalAtom_probability p a
  have incl : animalAtom a ⊆ {ω : Config | clusterVolume ω=((1:ℕ):ℕ∞)} := by
    rw [← animalAtom_partition (n:=1) (by decide)]
    exact subset_iUnion _ _
  apply lt_of_lt_of_le _ (measureReal_mono (μ:=siteLaw p) incl (measure_ne_top _ _))
  rw [prob]
  exact mul_pos (pow_pos p0 _) (pow_pos (sub_pos.mpr p1) _)

theorem positive_exact_mass (p : Icc (0:ℝ) 1) (p0:0<(p:ℝ)) (p1:(p:ℝ)<1) {n : ℕ} (hn:0<n) :
    0<fullVolumeMass p n := by
  have one := positive_singleton_mass p p0 p1
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  induction m with
  | zero => exact one
  | succ k ih =>
    have le := AnimalJoin.cluster_supermultiplicative p (Nat.succ_pos k) (by decide : 0<1)
    simpa only [Nat.cast_one,one_mul] using lt_of_lt_of_le (mul_pos (ih (Nat.succ_pos _)) one) le

private theorem centered_ratio_bounds {n m : ℕ} (mn:m≤9*n) {u:ℝ} (small:|u|≤1/2) :
    exp (-(20*(n:ℝ)*|u|)) ≤ ratio n m u ∧ ratio n m u ≤ exp (20*(n:ℝ)*|u|) := by
  have L:=log_ratio mn small
  have positive:=ratio_pos (n:=n) (m:=m) small
  have nu: (0:ℝ)≤n := Nat.cast_nonneg _
  have mu: (0:ℝ)≤m := Nat.cast_nonneg _
  have mb: (m:ℝ) ≤9*n := by exact_mod_cast mn
  have ab : |(n:ℝ)-m| ≤ 9*n := abs_le.mpr ⟨by linarith,by linarith⟩
  have g : |((n:ℝ)-m)*u|≤9*n*|u| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right ab (abs_nonneg _)
  have both:=abs_le.mp g
  have sq : u^2≤(1/2:ℝ)*|u| := by
    rw [←sq_abs u,pow_two]
    exact mul_le_mul_of_nonneg_right small (abs_nonneg _)
  have err:=mul_le_mul_of_nonneg_left sq (show 0≤20*(n:ℝ) by positivity)
  have nc:0≤(n:ℝ)*|u|:=by positivity
  constructor
  · rw [← Real.exp_log positive]
    exact Real.exp_le_exp.mpr (by nlinarith only [L.1,both.1,err,nc])
  · rw [←Real.exp_log positive]
    exact Real.exp_le_exp.mpr (by nlinarith only [L.2,both.2,nc])

theorem central_unregularized_finite {n:ℕ} (hn:0<n) (p:Icc (0:ℝ) 1)
    (small:|2*(p:ℝ)-1|≤1/2) :
    let a:=20*(n:ℝ)*|2*(p:ℝ)-1|
    exp (-a)*fullVolumeMass critical n ≤ fullVolumeMass p n ∧
      fullVolumeMass p n ≤ exp a*fullVolumeMass critical n := by
  intro a
  let u:=2*(p:ℝ)-1
  let w (a : Animal n):=(1/2:ℝ)^n*(1/2:ℝ)^(animalBoundary a.val).card
  have hs : HasSum w (fullVolumeMass critical n) := by
    simpa only [w,critical,show 1-(1/2:ℝ)=1/2 by norm_num] using hasSum_animal_size_law critical hn
  have hp := hasSum_animal_size_law p hn
  have identity (x:Animal n) : ratio n (animalBoundary x.val).card u*w x =
      (p:ℝ)^n*(1-(p:ℝ))^(animalBoundary x.val).card := by
    dsimp only [ratio,u,w]
    calc _ = ((1+(2*(p:ℝ)-1))*(1/2))^n*((1-(2*(p:ℝ)-1))*(1/2))^(animalBoundary x.val).card := by
             rw [mul_pow,mul_pow]; ring
         _ = _ := by congr 2 <;> ring
  have compare (x:Animal n) := centered_ratio_bounds
    (show (animalBoundary x.val).card≤9*n from (animalBoundary_card_le _).trans_eq (congrArg (9*·) x.property.1)) small
  constructor
  · apply hasSum_le _ (hs.mul_left (exp (-a))) hp
    intro x
    rw [←identity x]
    exact mul_le_mul_of_nonneg_right (compare x).1 (by dsimp only [w];positivity)
  · apply hasSum_le _ hp (hs.mul_left (exp a))
    intro x
    rw [←identity x]
    exact mul_le_mul_of_nonneg_right (compare x).2 (by dsimp only [w];positivity)

theorem central_unregularized_ratio {p:ℕ→Icc (0:ℝ) 1}
    (scale:Tendsto (fun n:ℕ=>(n:ℝ)*|2*(p n:ℝ)-1|) atTop (𝓝 0)) :
    Tendsto (fun n:ℕ=>fullVolumeMass (p n) n / fullVolumeMass critical n) atTop (𝓝 1) := by
  let t (n:ℕ):=20*((n:ℝ)*|2*(p n:ℝ)-1|)
  have zero : Tendsto t atTop (𝓝 0) := by simpa only [t,mul_zero] using scale.const_mul 20
  have down : Tendsto (fun n=>exp (-(t n))) atTop (𝓝 1) := by
    rw [←Real.exp_zero]; exact Real.continuous_exp.continuousAt.tendsto.comp (by simpa using zero.neg)
  have up : Tendsto (fun n=>exp (t n)) atTop (𝓝 1) := by
    rw [←Real.exp_zero]; exact Real.continuous_exp.continuousAt.tendsto.comp zero
  have eventual : ∀ᶠ n:ℕ in atTop, exp (-(t n))≤ fullVolumeMass (p n) n/fullVolumeMass critical n ∧
      fullVolumeMass (p n) n/fullVolumeMass critical n ≤ exp (t n) := by
    filter_upwards [eventually_ge_atTop (1:ℕ),scale.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2))] with n hn small
    have n1:(1:ℝ)≤n := by exact_mod_cast hn
    have uu := (le_mul_of_one_le_left (abs_nonneg (2*(p n:ℝ)-1)) n1).trans small.le
    have cp:=positive_exact_mass critical (by norm_num [critical]) (by norm_num [critical]) hn
    have H:=central_unregularized_finite hn (p n) uu
    exact ⟨(le_div_iff₀ cp).2 (by simpa only [t,mul_assoc] using H.1),
      (div_le_iff₀ cp).2 (by simpa only [t,mul_assoc] using H.2)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' down up (eventual.mono fun _ h=>h.1)
    (eventual.mono fun _ h=>h.2)

/-- The subwindow of square-root width, now without a regularizer,
whenever the genuine critical mass has an eventual polynomial floor. -/
theorem central_ratio_of_polynomial_floor {p:ℕ→Icc (0:ℝ) 1}
    (scale:Tendsto (fun n=>sizeObservationScale n*|2*(p n:ℝ)-1|) atTop (𝓝 0))
    {H:ℝ} (H0:0≤H) (floor:∀ᶠ n:ℕ in atTop,(n:ℝ)^(-H)≤fullVolumeMass critical n) :
    Tendsto (fun n:ℕ=>fullVolumeMass (p n) n / fullVolumeMass critical n) atTop (𝓝 1) := by
  let c (n:ℕ):=fullVolumeMass critical n
  let y (n:ℕ):=fullVolumeMass (p n) n
  let h (n:ℕ):=(n:ℝ)^(-H)
  have old := critical_size_flatness scale H0
  have large : Tendsto (fun n:ℕ=> 2*(|y n-c n|/(c n+h n))) atTop (𝓝 0) := by
    simpa only [y,c,h,mul_zero] using old.const_mul 2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (.of_forall fun n=>norm_nonneg _) _ large
  filter_upwards [floor,eventually_gt_atTop (0:ℕ)] with n bound npos
  have hp : 0<h n := Real.rpow_pos_of_pos (Nat.cast_pos.mpr npos) _
  have cp : 0<c n := hp.trans_le bound
  have den : 0<c n+h n := add_pos cp hp
  change ‖y n/c n-1‖ ≤ 2*(|y n-c n|/(c n+h n))
  rw [Real.norm_eq_abs, div_sub_one cp.ne',abs_div,abs_of_pos cp]
  apply (div_le_iff₀ cp).2
  have w := mul_le_mul_of_nonneg_left (show c n+h n ≤ 2*c n by change h n≤c n at bound;linarith) (abs_nonneg (y n-c n))
  calc |y n-c n| = |y n-c n| *(c n+h n)/(c n+h n) := by field_simp
       _ ≤ |y n-c n| *(2*c n)/(c n+h n) := div_le_div_of_nonneg_right w den.le
       _ = 2*(|y n-c n|/(c n+h n))*c n := by ring

#print axioms central_ratio_of_polynomial_floor

#print axioms positive_exact_mass
#print axioms central_unregularized_finite
#print axioms central_unregularized_ratio
end KiwiLean.R404.Triangular
end
/-! A scale-wise positive exact atom and one bounded discrete derivative
give a WHOLE interval of good atoms. Boundedly many members of a single
such interval add up to any target integer, with all rounding explicit.
This avoids assuming a polynomial lower bound for each exact mass. -/
noncomputable section
open Real Filter
open scoped BigOperators Topology
namespace KiwiLean.R404.IntervalSmoothing

theorem variation {q : ℕ → ℝ} {a : ℕ} (a0 : 0<a) {ρ C : ℝ} (ρ0:0≤ρ) (C0:0≤C)
    (diff : ∀j≥a,|q (j+1)-q j| ≤ C*(j:ℝ)^(-(ρ+1))) (d:ℕ) :
    |q (a+d)-q a| ≤ (d:ℝ)*C*(a:ℝ)^(-(ρ+1)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have ap : 0<(a:ℝ) := by exact_mod_cast a0
    have le : (a:ℝ) ≤ ((a+d:ℕ):ℝ) := by exact_mod_cast Nat.le_add_right a d
    have pw : ((a+d:ℕ):ℝ)^(-(ρ+1)) ≤ (a:ℝ)^(-(ρ+1)) :=
      Real.rpow_le_rpow_of_nonpos ap le (by linarith)
    have one := (diff (a+d) (Nat.le_add_right _ _)).trans (mul_le_mul_of_nonneg_left pw C0)
    calc |q (a+(d+1))-q a| ≤ |q (a+(d+1))-q (a+d)|+|q (a+d)-q a| := abs_sub_le _ _ _
         _ ≤ C*(a:ℝ)^(-(ρ+1))+(d:ℝ)*C*(a:ℝ)^(-(ρ+1)) := add_le_add one ih
         _ = _ := by push_cast; ring

theorem interval_lower {q : ℕ → ℝ} {a D : ℕ} (ap : 0<a) (Dp : 0<D)
    {ρ C δ : ℝ} (ρ0:0≤ρ) (C0:0≤C) (δp:0<δ) (cost:2*C≤δ*(D:ℝ))
    (mass : δ*(a:ℝ)^(-ρ)≤q a) (diff : ∀j≥a,|q (j+1)-q j|≤C*(j:ℝ)^(-(ρ+1)))
    {d : ℕ} (dd : d≤a/D) : (δ/2)*(a:ℝ)^(-ρ)≤q (a+d) := by
  have aP : 0<(a:ℝ) := by exact_mod_cast ap
  have dd' : d*D≤a := (Nat.le_div_iff_mul_le Dp).mp dd
  have ddR : (d:ℝ)*(D:ℝ)≤a := by exact_mod_cast dd'
  have δd : (d:ℝ)*C ≤ (δ/2)*(a:ℝ) := by
    have g := mul_le_mul_of_nonneg_left cost (Nat.cast_nonneg d (α:=ℝ))
    have h := mul_le_mul_of_nonneg_left ddR δp.le
    nlinarith only [g,h]
  have pw : (a:ℝ)*(a:ℝ)^(-(ρ+1)) = (a:ℝ)^(-ρ) := by
    calc (a:ℝ)*(a:ℝ)^(-(ρ+1)) = (a:ℝ)^(1:ℝ)*(a:ℝ)^(-(ρ+1)) := by rw [Real.rpow_one]
         _ = _ := by rw [← Real.rpow_add aP]; congr 1; ring
  have v := le_abs_self (q a-q (a+d))
  rw [abs_sub_comm] at v
  have bd := (v.trans (variation ap ρ0 C0 diff d)).trans (mul_le_mul_of_nonneg_right δd
    (Real.rpow_nonneg aP.le _))
  rw [mul_assoc, pw] at bd
  linarith

/-- Allocate the entire integer remainder across k parts, each of width w. -/
theorem distribute (k w r a : ℕ) (bound : r ≤ k*w) :
    ∃ ℓ : List ℕ, ℓ.length=k ∧ ℓ.sum=k*a+r ∧ ∀ x∈ℓ, a≤x ∧ x≤a+w := by
  induction k generalizing r with
  | zero =>
    have : r=0 := by simpa using bound
    exact ⟨[],rfl,by simp [this],by simp⟩
  | succ k ih =>
    let h:=min w r
    have left : r-h≤k*w := by
      dsimp only [h]
      rw [Nat.succ_mul] at bound
      rcases le_total w r with wr|rw
      · rw [min_eq_left wr]; omega
      · rw [min_eq_right rw]; omega
    obtain ⟨xs,ln,sm,all⟩ := ih (r-h) left
    refine ⟨(a+h)::xs,by simp [ln],?_,?_⟩
    · simp only [List.sum_cons,sm,Nat.succ_mul]
      have := min_le_right w r
      dsimp only [h]; omega
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact ⟨Nat.le_add_right _ _,Nat.add_le_add_left (min_le_left _ _) _⟩
      · exact all x hx

/-- Take one good interval at scale n/T with T=4DM. The selected
summands remain at scale n and their number never exceeds 2T. -/
theorem bounded_allocation {M D : ℕ} (Mp:0<M) (Dp:0<D) {n a : ℕ}
    (scale : 2*(4*D*M)*D≤n) (lo:n/(4*D*M)≤a) (hi:a≤M*(n/(4*D*M))) :
    ∃ l : List ℕ, l≠[] ∧ l.length≤2*(4*D*M) ∧ l.sum=n ∧
      ∀x∈l,a≤x ∧ x≤a+a/D := by
  let T:=4*D*M
  let N:=n/T
  have Tp:0<T := by dsimp [T]; positivity
  have Hp : 2*D≤N := (Nat.le_div_iff_mul_le Tp).2 (by dsimp only [T] at *; nlinarith only [scale])
  have Np:0<N := by omega
  have ap : 0<a := by change N≤a at lo; omega
  have one : 0<a/D := (Nat.div_pos (by change N≤a at lo; omega) Dp)
  have Na : N≤a := lo
  have aM : a≤M*N := hi
  have base : T*N≤n := by simpa only [N,Nat.mul_comm] using Nat.div_mul_le_self n T
  have scale4 : (2*D)*a≤n := by
    have mul := Nat.mul_le_mul_left (2*D) aM
    dsimp only [T] at base
    nlinarith only [mul,base,Nat.zero_le (D*M*N)]
  have ks : 2*D ≤ n/a := (Nat.le_div_iff_mul_le ap).2 scale4
  have apart : a<D*(a/D+1) := by
    have A := Nat.div_add_mod a D
    have m := Nat.mod_lt a Dp
    nlinarith only [A,m]
  have cap : a≤(n/a)*(a/D) := by
    have more := Nat.mul_le_mul_right (a/D) ks
    have extra := Nat.mul_le_mul_left D one
    nlinarith only [more,apart,extra]
  have ns : n<T*(N+1) := by
    have A := Nat.div_add_mod n T
    have m := Nat.mod_lt n Tp
    dsimp only [N]
    nlinarith only [A,m]
  have hiK : n/a ≤ 2*T := by
    have edge : n < a*(2*T) := by
      have u := Nat.mul_le_mul_left T Na
      have v := Nat.mul_le_mul_left T (show 1≤N from Np)
      nlinarith only [ns,u,v]
    have divlt := (Nat.div_lt_iff_lt_mul ap).2 (by simpa only [Nat.mul_comm] using edge)
    omega
  have rcap : n%a≤(n/a)*(a/D) := (Nat.mod_lt n ap).le.trans cap
  obtain ⟨l,len,sum,parts⟩:=distribute (n/a) (a/D) (n%a) a rcap
  have nonempty : l≠[] := by
    intro eq
    rw [eq,List.length_nil] at len
    omega
  refine ⟨l,nonempty,len.trans_le hiK,?_,parts⟩
  rw [sum,Nat.mul_comm,Nat.div_add_mod]

#print axioms interval_lower
#print axioms bounded_allocation
end KiwiLean.R404.IntervalSmoothing
end
/-! No additive-basis theorem is used. Put the checked list from one
positive interval through the genuine supermultiplicative cluster
bound. The result is a uniform (not sharp) polynomial floor. -/
noncomputable section
open Real Filter
open scoped Topology
namespace KiwiLean.R404.IntervalSmoothing

theorem list_lower {q : ℕ → ℝ} (q0 : ∀j,0≤q j)
    (glue : ∀a b:ℕ,0<a → 0<b → q a*q b≤(b:ℝ)*q (a+b))
    {N : ℕ} (Np : 0<N) {u : ℝ} (up : 0≤u) {l : List ℕ} (has : l≠[])
    (size : l.sum≤N) (each : ∀x∈l,0<x ∧ (N:ℝ)*u≤q x) :
    u^l.length ≤ q l.sum := by
  induction l with
  | nil => exact (has rfl).elim
  | cons x l ih =>
    obtain ⟨xp,xq⟩ := each x List.mem_cons_self
    by_cases empty : l=[]
    · subst l
      simpa only [List.length_cons,List.length_nil,zero_add,pow_one,List.sum_cons,List.sum_nil,add_zero] using
        (le_trans (le_mul_of_one_le_left up (by exact_mod_cast Np : (1:ℝ)≤N)) xq)
    · have forall' := fun k (hk : k∈l) => each k (List.mem_cons_of_mem _ hk)
      have total : x+l.sum≤N := size
      have lq := ih empty (by omega) forall'
      have lp : 0<l.sum := by
        cases l with
        | nil => exact (empty rfl).elim
        | cons h t =>
          have := (forall' h List.mem_cons_self).1
          simp only [List.sum_cons];omega
      have p := glue l.sum x lp xp
      rw [add_comm l.sum x] at p
      have cap : (x:ℝ)*q (x+l.sum)≤(N:ℝ)*q (x+l.sum) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (show x≤N by omega)) (q0 _)
      have Npos : 0<(N:ℝ) := by exact_mod_cast Np
      apply (le_of_mul_le_mul_left _ Npos)
      calc (N:ℝ)*u^(x::l).length = u^l.length*((N:ℝ)*u) := by
             simp only [List.length_cons,pow_succ];ring
           _ ≤ q l.sum*q x := mul_le_mul lq xq (mul_nonneg Npos.le up) (q0 _)
           _ ≤ _ := p.trans cap

/-- Uniform in every sufficiently large integer, including ones whose
initial good atom occurs at a smaller location. The resulting exponent
is finite, but no claim about its sharpness is made. -/
theorem eventual_polynomial {q : ℕ → ℝ} (q0 : ∀j,0≤q j)
    (glue : ∀a b:ℕ,0<a → 0<b → q a*q b≤(b:ℝ)*q (a+b))
    {ρ δ C : ℝ} (ρ0:0≤ρ) (δp:0<δ) (C0:0≤C)
    {M : ℕ} (Mp:0<M)
    (block : ∀ᶠ N:ℕ in atTop, ∃a:ℕ, N≤a ∧ a≤M*N ∧ δ*(a:ℝ)^(-ρ)≤q a)
    (smooth : ∀ᶠ j:ℕ in atTop, |q (j+1)-q j|≤C*(j:ℝ)^(-(ρ+1))) :
    ∃ H:ℝ, 0≤H ∧ ∀ᶠ n:ℕ in atTop, (n:ℝ)^(-H)≤q n := by
  let D:ℕ:=⌈2*C/δ⌉₊+1
  have Dp:0<D:=Nat.succ_pos _
  have cost : 2*C≤δ*(D:ℝ) := by
    have d : 2*C/δ≤(D:ℝ) := (Nat.le_ceil _).trans (by dsimp only [D];push_cast;linarith)
    simpa only [mul_comm] using (div_le_iff₀ δp).mp d 
  let T:=4*D*M
  have Tp:0<T:=by dsimp [T];positivity
  obtain ⟨N₀,good⟩:=eventually_atTop.1 block
  obtain ⟨N₁,regular⟩:=eventually_atTop.1 smooth
  let N₂:=max 1 (max N₀ N₁)
  have two₀ : N₀≤N₂ := (le_max_left _ _).trans (le_max_right _ _)
  have two₁ : N₁≤N₂ := (le_max_right _ _).trans (le_max_right _ _)
  have twoP : 1≤N₂ := le_max_left _ _
  let K := 2*T
  let H := (ρ+2)*(K:ℝ)
  refine ⟨H,mul_nonneg (by linarith) (Nat.cast_nonneg _),?_⟩
  filter_upwards [eventually_ge_atTop (2*T*D),eventually_ge_atTop (N₂*T),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2/δ:ℝ))] with n nscale nlarge den
  change 2/δ≤(n:ℝ) at den
  let N:=n/T
  have Ns : N₂≤N := (Nat.le_div_iff_mul_le Tp).2 nlarge
  obtain ⟨a,Na,aM,amass⟩ := good N (two₀.trans Ns)
  obtain ⟨l,has,size,sum,parts⟩ := bounded_allocation Mp Dp nscale Na aM
  have ap : 0<a := (twoP.trans Ns).trans Na
  have ap' : 0<(a:ℝ) := by exact_mod_cast ap
  have nP : 0<n := by nlinarith only [nscale,show 0<2*T*D by positivity]
  have np : 0<(n:ℝ) := by exact_mod_cast nP
  have n1 : (1:ℝ)≤n := by exact_mod_cast nP
  have aN : a≤n := by
    have aa := Nat.mul_le_mul_right N (show M≤T by dsimp [T];nlinarith only [Nat.mul_le_mul_right M Dp])
    have nn := Nat.div_mul_le_self n T
    change a≤M*N at aM
    calc a ≤ M*N := aM
         _ ≤ T*N := aa
         _ ≤ n := by simpa only [N,Nat.mul_comm] using nn
  let u := (n:ℝ)^(-(ρ+2))
  have up : 0≤u := Real.rpow_nonneg np.le _
  have u1 : u≤1 := Real.rpow_le_one_of_one_le_of_nonpos n1 (by linarith)
  have small : (n:ℝ)⁻¹≤δ/2 := by
    rw [inv_le_iff_one_le_mul₀ np]
    have := (div_le_iff₀ δp).mp den
    nlinarith only [this]
  have gu : (n:ℝ)*u ≤ (δ/2)*(a:ℝ)^(-ρ) := by
    have eq : (n:ℝ)*u = (n:ℝ)⁻¹*(n:ℝ)^(-ρ) := by
      calc (n:ℝ)*u = (n:ℝ)^(1:ℝ)*(n:ℝ)^(-(ρ+2)) := by rw [Real.rpow_one]
           _ = (n:ℝ)^(-(1:ℝ))*(n:ℝ)^(-ρ) := by rw [←Real.rpow_add np,←Real.rpow_add np];congr 1;ring
           _ = _ := by rw [Real.rpow_neg_one]
    rw [eq]
    exact mul_le_mul small (Real.rpow_le_rpow_of_nonpos ap' (by exact_mod_cast aN) (by linarith))
      (Real.rpow_nonneg np.le _) (by linarith)
  have all (x : ℕ) (hx:x∈l) : 0<x ∧ (n:ℝ)*u≤q x := by
    obtain ⟨lo,hi⟩:= parts x hx
    refine ⟨ap.trans_le lo,gu.trans ?_⟩
    have d : x-a≤a/D := by omega
    have reg : ∀j≥a,|q (j+1)-q j|≤C*(j:ℝ)^(-(ρ+1)) := fun j ja => regular j ((two₁.trans Ns).trans (Na.trans ja))
    have ans := interval_lower ap Dp ρ0 C0 δp cost amass reg d
    rwa [Nat.add_sub_of_le lo] at ans
  have final := list_lower q0 glue nP up has sum.le all
  rw [sum] at final
  apply le_trans _ final
  calc (n:ℝ)^(-H) = u^K := by
         dsimp only [u,H]
         rw [← Real.rpow_mul_natCast np.le];congr 1;ring
       _ ≤ u^l.length := pow_le_pow_of_le_one up u1 size

#print axioms eventual_polynomial
end KiwiLean.R404.IntervalSmoothing
end
/-! Exact finite cumulative cluster-volume measure and its Abelian
normalization. No compact-window profile or external spatial inputs are
needed to define the tail or derive its scaling law from the masses. -/
noncomputable section
open Set Filter Function Finset MeasureTheory
open scoped ENNReal Topology
namespace KiwiLean.R404.Triangular
def finiteClusterVolumeTail (p : Set.Icc (0:ℝ) 1) (n : ℕ) : ℝ :=
  (siteLaw p).real {ω | (n : ℕ∞) ≤ clusterVolume ω ∧ clusterVolume ω ≠ ⊤}

theorem hasSum_finiteClusterVolumeTail (p : Set.Icc (0:ℝ) 1) (n : ℕ) :
    HasSum (fun k : ℕ => fullVolumeMass p (n+k)) (finiteClusterVolumeTail p n) := by
  let A (k : ℕ) : Set Config := {ω | clusterVolume ω = ((n+k : ℕ):ℕ∞)}
  have hM (k : ℕ) : MeasurableSet (A k) := measurable_clusterVolume (measurableSet_singleton _)
  have hD : Pairwise (Disjoint on A) := by
    intro k l hkl
    apply Set.disjoint_left.mpr
    intro ω hk hl
    have H : ((n+k : ℕ):ℕ∞) = ((n+l : ℕ):ℕ∞) := hk.symm.trans hl
    exact hkl (Nat.add_left_cancel (by exact_mod_cast H))
  have hU : (⋃ k, A k) = {ω | (n : ℕ∞) ≤ clusterVolume ω ∧ clusterVolume ω ≠ ⊤} := by
    ext ω
    constructor
    · intro hw
      obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hw
      change clusterVolume ω = ((n+k : ℕ):ℕ∞) at hk
      rw [Set.mem_ofPred,hk]
      exact ⟨by exact_mod_cast Nat.le_add_right n k, ENat.natCast_ne_top _⟩
    · intro hw
      have hl := ENat.toNat_le_toNat hw.1 hw.2
      have hN : n ≤ (clusterVolume ω).toNat := by simpa only [ENat.toNat_natCast] using hl
      refine Set.mem_iUnion.mpr ⟨(clusterVolume ω).toNat-n,?_⟩
      change clusterVolume ω = ((n+((clusterVolume ω).toNat-n) : ℕ):ℕ∞)
      rw [Nat.add_comm n,Nat.sub_add_cancel hN,ENat.natCast_toNat hw.2]
  let μ := siteLaw p
  have E : μ (⋃ k, A k) = ∑' k, μ (A k) := measure_iUnion hD hM
  have hFin : (∑' k, μ (A k)) ≠ ⊤ := E ▸ measure_ne_top μ _
  change HasSum (fun k => (μ (A k)).toReal) ((μ {ω | (n:ℕ∞) ≤ clusterVolume ω ∧ clusterVolume ω ≠ ⊤}).toReal)
  rw [← hU,E,ENNReal.tsum_toReal_eq (fun k => measure_ne_top μ (A k))]
  exact ENNReal.hasSum_toReal hFin

end KiwiLean.R404.Triangular
end
/-! Positive exact-size mass in **every** bounded-ratio block of sizes.
This follows from actual two-sided cumulative estimates, not convergence.
It prevents arbitrarily long multiplicative gaps in the support of the
normalized mass. -/
noncomputable section
open Set MeasureTheory Filter Real Finset
open scoped ENNReal Topology
namespace KiwiLean.R404.Triangular

theorem finiteVolumeTail_split_interval (p:Icc (0:ℝ) 1) (n r:ℕ) :
    (∑ i∈Finset.range r, fullVolumeMass p (n+i))+finiteClusterVolumeTail p (n+r)=finiteClusterVolumeTail p n := by
  have H:=hasSum_finiteClusterVolumeTail p n
  have T:=hasSum_finiteClusterVolumeTail p (n+r)
  have he:(∑'i:ℕ,fullVolumeMass p (n+(i+r)))=finiteClusterVolumeTail p (n+r):=by
    simpa only [Nat.add_assoc,Nat.add_comm r] using T.tsum_eq
  have eq:=H.summable.sum_add_tsum_nat_add r
  change _+(∑'i:ℕ,fullVolumeMass p (n+(i+r)))=_ at eq
  rwa [he,H.tsum_eq] at eq

theorem finite_size_positive_in_every_block (p:Icc (0:ℝ) 1) {ζ a B:ℝ} (zpos:0<ζ) (apos:0<a)
    (tail:∀ n:ℕ,0<n → a*(n:ℝ)^(-ζ)≤finiteClusterVolumeTail p n ∧
      finiteClusterVolumeTail p n≤B*(n:ℝ)^(-ζ)) :
    ∃ M:ℕ,2≤M ∧ ∃δ:ℝ,0<δ ∧ ∀n:ℕ,0<n →
      ∃j:ℕ,n≤j ∧ j<M*n ∧ δ≤(n:ℝ)^(1+ζ)*fullVolumeMass p j := by
  have lim:Tendsto (fun m:ℕ=>B*(m:ℝ)^(-ζ)) atTop (𝓝 0):=by
    simpa only [mul_zero,Function.comp_apply] using ((tendsto_rpow_neg_atTop zpos).comp tendsto_natCast_atTop_atTop).const_mul B
  obtain ⟨M,M2,mulBelow⟩:=((eventually_ge_atTop (2:ℕ)).and (lim.eventually (eventually_lt_nhds (half_pos apos)))).exists
  have Mp:0<(M:ℝ):=Nat.cast_pos.mpr (by omega)
  let δ:=a/(4*(M:ℝ))
  have δp:0<δ:=by dsimp only [δ];positivity
  refine ⟨M,M2,δ,δp,?_⟩
  intro n hn
  have np:0<(n:ℝ):=Nat.cast_pos.mpr hn
  let r:=M*n-n
  have Mn:n≤M*n:=by simpa only [one_mul] using Nat.mul_le_mul_right n (show 1≤M by omega)
  have eq:n+r=M*n:=by dsimp [r];omega
  have q:0<(n:ℝ)^(-ζ):=Real.rpow_pos_of_pos np _
  have gap:finiteClusterVolumeTail p (n+r) ≤ (a/2)*(n:ℝ)^(-ζ):=by
    have H:=(tail (M*n) (lt_of_lt_of_le hn Mn)).2
    rw [eq]
    refine H.trans ?_
    rw [Nat.cast_mul,Real.mul_rpow Mp.le np.le,←mul_assoc]
    exact mul_le_mul_of_nonneg_right mulBelow.le q.le
  let mass0:=δ*(n:ℝ)^(-(1+ζ))
  have massp:0<mass0:=mul_pos δp (Real.rpow_pos_of_pos np _)
  have am:(M:ℝ)*(n:ℝ)*mass0=(a/4)*(n:ℝ)^(-ζ):=by
    have he:(n:ℝ)*(n:ℝ)^(-(1+ζ))=(n:ℝ)^(-ζ):=by
      conv_lhs=>lhs;rw [←Real.rpow_one (n:ℝ)]
      rw [←Real.rpow_add np];congr 1;ring
    dsimp only [mass0,δ]
    calc
      _ = ((M:ℝ)*(a/(4*(M:ℝ))))*((n:ℝ)*(n:ℝ)^(-(1+ζ))):=by ring
      _ = _ := by rw [he];field_simp
  have posi:∃i∈Finset.range r,mass0≤fullVolumeMass p (n+i):=by
    by_contra! h
    have S: (∑i∈Finset.range r,fullVolumeMass p (n+i))≤(a/4)*(n:ℝ)^(-ζ):=calc
      _ ≤ ∑_i∈Finset.range r,mass0:=Finset.sum_le_sum (fun i hi=>(h i hi).le)
      _ = (r:ℝ)*mass0:=by simp
      _ ≤ ((M:ℝ)*(n:ℝ))*mass0:=by
          apply mul_le_mul_of_nonneg_right _ massp.le
          exact_mod_cast (show r≤M*n by dsimp [r];omega)
      _ = _:=am
    have base:=(tail n hn).1
    have s:=finiteVolumeTail_split_interval p n r
    have hpos:=mul_pos apos q
    linarith only [base,S,gap,s,hpos]
  obtain ⟨i,hi,good⟩:=posi
  have ir:=Finset.mem_range.mp hi
  refine ⟨n+i,Nat.le_add_right _ _,by omega,?_⟩
  have gt:=mul_le_mul_of_nonneg_left good (Real.rpow_nonneg np.le (1+ζ))
  change (n:ℝ)^(1+ζ)*(δ*(n:ℝ)^(-(1+ζ)))≤_ at gt
  rwa [mul_left_comm _ δ,←Real.rpow_add np,add_neg_cancel,Real.rpow_zero,mul_one] at gt

#print axioms finite_size_positive_in_every_block
end KiwiLean.R404.Triangular
end
/-! Local-to-pointwise inference for the actual critical law. Its inputs
are the standard two-sided critical finite-cluster tail and the first
pointwise difference upper, not a local limit, positivity hypothesis at
every volume, near-critical input, or assumption about a profile. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped ENNReal Topology
namespace KiwiLean.R404.Triangular
open KiwiLean.R398.Arm

theorem critical_polynomial_from_tail_and_first_difference
    {a B C : ℝ} (ap:0<a) (C0:0≤C)
    (tail:∀ n:ℕ,0<n → a*(n:ℝ)^(-(5/91:ℝ))≤finiteClusterVolumeTail critical n ∧
      finiteClusterVolumeTail critical n≤B*(n:ℝ)^(-(5/91:ℝ)))
    (first:∀ᶠ n:ℕ in atTop,(n:ℝ)^(1+5/91+(1:ℝ)) * |diff 1 (fullVolumeMass critical) n| ≤ C) :
    ∃ H:ℝ,0≤H ∧ ∀ᶠ n:ℕ in atTop,(n:ℝ)^(-H)≤fullVolumeMass critical n := by
  let ρ:ℝ:=1+5/91
  have ρ0:0≤ρ := by norm_num [ρ]
  obtain ⟨M,M2,δ,dp,atoms⟩ := finite_size_positive_in_every_block critical (by norm_num : (0:ℝ)<5/91) ap tail
  have block:∀ᶠ N:ℕ in atTop, ∃j:ℕ,N≤j ∧ j≤M*N ∧ δ*(j:ℝ)^(-ρ)≤fullVolumeMass critical j := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N Np
    obtain ⟨j,Nj,jM,h⟩:=atoms N Np
    have pos:0<(N:ℝ):=Nat.cast_pos.mpr Np
    have dec:(j:ℝ)^(-ρ)≤(N:ℝ)^(-ρ) := Real.rpow_le_rpow_of_nonpos pos (by exact_mod_cast Nj) (neg_nonpos.mpr ρ0)
    refine ⟨j,Nj,jM.le,(mul_le_mul_of_nonneg_left dec dp.le).trans ?_⟩
    rw [Real.rpow_neg pos.le,←div_eq_mul_inv,div_le_iff₀ (Real.rpow_pos_of_pos pos ρ),mul_comm]
    exact h
  have smooth:∀ᶠ j:ℕ in atTop,|fullVolumeMass critical (j+1)-fullVolumeMass critical j|
      ≤ C*(j:ℝ)^(-(ρ+1)) := by
    filter_upwards [first,eventually_gt_atTop (0:ℕ)] with j h jp
    have pos:0<(j:ℝ):=Nat.cast_pos.mpr jp
    rw [Real.rpow_neg pos.le,←div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos pos _),mul_comm]
    exact h
  exact IntervalSmoothing.eventual_polynomial (fun _=>measureReal_nonneg)
    (fun _ _ ha hb=>AnimalJoin.cluster_supermultiplicative critical ha hb) ρ0 dp C0 (by omega : 0<M) block smooth

theorem true_central_of_tail_and_first_difference
    {p:ℕ→Icc (0:ℝ) 1}
    (scale:Tendsto (fun n=>sizeObservationScale n*|2*(p n:ℝ)-1|) atTop (𝓝 0))
    {a B C:ℝ} (ap:0<a) (C0:0≤C)
    (tail:∀ n:ℕ,0<n → a*(n:ℝ)^(-(5/91:ℝ))≤finiteClusterVolumeTail critical n ∧
      finiteClusterVolumeTail critical n≤B*(n:ℝ)^(-(5/91:ℝ)))
    (first:∀ᶠ n:ℕ in atTop,(n:ℝ)^(1+5/91+(1:ℝ)) * |diff 1 (fullVolumeMass critical) n| ≤ C) :
    Tendsto (fun n:ℕ=>fullVolumeMass (p n) n / fullVolumeMass critical n) atTop (𝓝 1) := by
  obtain ⟨H,H0,floor⟩:=critical_polynomial_from_tail_and_first_difference ap C0 tail first
  exact central_ratio_of_polynomial_floor scale H0 floor

#print axioms critical_polynomial_from_tail_and_first_difference
#print axioms true_central_of_tail_and_first_difference
end KiwiLean.R404.Triangular

/-! Multiplicative-block mass and the genuine animal gluing law suffice
for a quasi-polynomial floor, without a local Fourier estimate, a
derivative bound or an additive-basis black box. -/
noncomputable section
open Real Filter
open scoped Topology
namespace KiwiLean.R404.IntervalSmoothing

/-- At each dyadic scale use at most 2M copies of one available good
size, then recurse only on the ordinary integer remainder. -/
theorem dyadic_size_allocation {M S:ℕ} (_mp:0<M) (sp:0<S) {G:ℕ→Prop} (one:G 1)
    (block:∀N:ℕ,S≤N→∃a:ℕ,N≤a ∧ a≤M*N ∧ G a) (k n:ℕ) (cap:n<M*(S*2^k)) :
    ∃l:List ℕ,l.sum=n ∧ l.length≤M*S+(2*M)*k ∧ ∀x∈l,0<x ∧ G x := by
  induction k generalizing n with
  | zero =>
    refine ⟨List.replicate n 1,by simp,by simpa using cap.le,?_⟩
    intro x h
    obtain rfl : x=1 := List.eq_of_mem_replicate h
    exact ⟨by decide,one⟩
  | succ k ih =>
    let N := S*2^k
    have sn:S≤N := Nat.le_mul_of_pos_right _ (by positivity)
    obtain ⟨a,na,am,good⟩:=block N sn
    have ap : 0<a := (sp.trans_le sn).trans_le na
    have small : n%a<M*(S*2^k) := (Nat.mod_lt _ ap).trans_le am
    obtain ⟨r,sum,sz,parts⟩ := ih _ small
    have cap':n<(2*M)*N := by
      calc n < M*(S*2^(k+1)) := cap
           _ = (2*M)*N := by dsimp only [N];rw [pow_succ];ring
    have copies : n/a≤2*M := by
      exact ((Nat.div_lt_iff_lt_mul ap).2 (cap'.trans_le (Nat.mul_le_mul_left _ na))).le
    refine ⟨List.replicate (n/a) a ++ r,?_,?_,?_⟩
    · simp only [List.sum_append,List.sum_replicate,sum,nsmul_eq_mul]
      exact Nat.div_add_mod' n a
    · simp only [List.length_append,List.length_replicate,Nat.mul_succ]
      omega
    · intro x h
      rcases List.mem_append.mp h with hh|hh
      · obtain rfl : x=a := List.eq_of_mem_replicate hh
        exact ⟨ap,good⟩
      · exact parts x hh

theorem quasipolynomial_floor {q:ℕ→ℝ} (q0:∀n,0≤q n) (q1:0<q 1)
    (glue:∀a b:ℕ,0<a→0<b→q a*q b≤(b:ℝ)*q (a+b))
    {ρ δ:ℝ} (ρ0:0≤ρ) (δp:0<δ) {M:ℕ} (mp:0<M)
    (block:∀ᶠ N:ℕ in atTop,∃a:ℕ,N≤a ∧ a≤M*N ∧ δ*(a:ℝ)^(-ρ)≤q a) :
    ∃K:ℝ,0<K ∧ ∀ᶠ n:ℕ in atTop,exp (-K*(log (n:ℝ))^2)≤q n := by
  obtain ⟨S₀,avail⟩ := eventually_atTop.1 block
  let S:=max 1 S₀
  let d:=min (q 1) δ
  have sp:0<S:=le_max_left 1 _
  have dp:0<d:=lt_min q1 δp
  let G (a:ℕ) := d*(a:ℝ)^(-ρ)≤q a
  have one:G 1 := by simpa only [G,Nat.cast_one,Real.one_rpow,mul_one] using (min_le_left (q 1) δ)
  have pick (N:ℕ) (ok:S≤N):∃a:ℕ,N≤a ∧ a≤M*N ∧ G a := by
    obtain ⟨a,na,ma,mass⟩:=avail N ((le_max_right _ _).trans ok)
    exact ⟨a,na,ma,(mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans mass⟩
  let A:ℝ:=(M:ℝ)*(S:ℝ)+2*M+(2*M)/log 2
  have logpos:0<log 2:=Real.log_pos (by norm_num)
  have mp':0<(M:ℝ):=by exact_mod_cast mp
  have Ap:0<A:=by dsimp only [A];positivity
  let K := (ρ+2)*A
  refine ⟨K,mul_pos (by linarith) Ap,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/d:ℝ)),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (1:ℝ))] with n np huge loglarge
  change (1:ℝ)/d≤n at huge
  change 1≤log (n:ℝ) at loglarge
  have np':0<(n:ℝ):=by exact_mod_cast np
  let k:=Nat.log 2 n
  have cap:n<M*(S*2^(k+1)) := by
    refine (Nat.lt_pow_succ_log_self (by decide : 1<2) _).trans_le ?_
    dsimp [k]; exact (Nat.le_mul_of_pos_left _ sp).trans (Nat.le_mul_of_pos_left _ mp)
  obtain ⟨l,sum,sz,parts⟩:=dyadic_size_allocation mp sp one pick (k+1) n cap
  have has:l≠[] := by rintro rfl;simp at sum;omega
  have leelem(x:ℕ)(hx:x∈l):x≤n:=sum ▸ List.le_sum_of_mem hx
  let u := (n:ℝ)^(-(ρ+2))
  have up : 0≤u := Real.rpow_nonneg np'.le _
  have each (x:ℕ) (hx:x∈l):0<x ∧ (n:ℝ)*u≤q x := by
    obtain ⟨xp,hg⟩:=parts x hx
    refine ⟨xp,?_⟩
    have eq:(n:ℝ)*u=(n:ℝ)⁻¹*(n:ℝ)^(-ρ) := by
      calc _ = (n:ℝ)^(1:ℝ)*(n:ℝ)^(-(ρ+2)) := by rw [Real.rpow_one]
           _ = (n:ℝ)^(-(1:ℝ))*(n:ℝ)^(-ρ) := by rw [←Real.rpow_add np',←Real.rpow_add np'];congr 1;ring
           _ = _ := by rw [Real.rpow_neg_one]
    rw [eq]
    apply le_trans _ hg
    apply mul_le_mul _ (Real.rpow_le_rpow_of_nonpos (by exact_mod_cast xp) (by exact_mod_cast leelem x hx) (by linarith)) (Real.rpow_nonneg np'.le _) dp.le
    rw [inv_le_iff_one_le_mul₀ np']
    have dd:1≤(n:ℝ)*d := (div_le_iff₀ dp).mp huge
    linarith only [dd,show d*(n:ℝ)=(n:ℝ)*d by ring]
  have low:=list_lower q0 glue np up has sum.le each
  rw [sum] at low
  have ks:(k:ℝ)≤log (n:ℝ)/log 2 := by
    apply (le_div_iff₀ logpos).2
    have pw:(2:ℝ)^k≤n := by exact_mod_cast Nat.pow_log_le_self 2 np.ne'
    have h:=Real.log_le_log (by positivity) pw
    rwa [Real.log_pow] at h
  have ls:(l.length:ℝ)≤A*log (n:ℝ) := by
    have sz':(l.length:ℝ)≤(M:ℝ)*S+(2*M)*((k:ℝ)+1) := by exact_mod_cast sz
    have kk: (2*(M:ℝ))*(k:ℝ)≤(2*(M:ℝ))/log 2*log (n:ℝ) :=
      (mul_le_mul_of_nonneg_left ks (by positivity)).trans_eq (by ring)
    have base := mul_le_mul_of_nonneg_left loglarge (show 0≤(M:ℝ)*S+2*M by positivity)
    dsimp only [A];linarith only [sz',kk,base]
  apply le_trans _ low
  dsimp only [u]
  rw [Real.rpow_def_of_pos np',←Real.exp_nat_mul,Real.exp_le_exp]
  dsimp only [K]
  have main:=mul_le_mul_of_nonneg_right ls (mul_nonneg (show 0≤ρ+2 by linarith) (Real.log_natCast_nonneg n))
  nlinarith only [main]

#print axioms dyadic_size_allocation
#print axioms quasipolynomial_floor
end KiwiLean.R404.IntervalSmoothing

/-! An entropy-sensitive true relative change estimate for an actual
cluster-size atom. It applies without polynomial regularization or a
power-law lower bound. No differentiated Fourier estimate is used. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped ENNReal Classical Topology
namespace KiwiLean.R404.Triangular
open KiwiLean.R398.Arm

theorem finite_entropy_ratio {n:ℕ} (hn:0<n) (p:Icc (0:ℝ) 1) {h:ℝ}
    (h2:2≤h) (cap:h≤(n:ℝ)/4) (floor:exp (-h)≤fullVolumeMass critical n)
    (small:sqrt ((n:ℝ)*h)*|2*(p:ℝ)-1|≤1) :
    |fullVolumeMass p n/fullVolumeMass critical n-1| ≤
      exp (100*(sqrt ((n:ℝ)*h)*|2*(p:ℝ)-1|))-1+2*exp (-19*h) := by
  let x:ℝ:=n
  let t:=sqrt (h/x)
  let s:=sqrt (x*h)
  let u:=2*(p:ℝ)-1
  let a:=s*|u|
  let W:=80*s
  have xp:0<x:=Nat.cast_pos.mpr hn
  have hp:0<h:=by linarith
  have tp:0<t:=Real.sqrt_pos.mpr (div_pos hp xp)
  have st0:0<s:=Real.sqrt_pos.mpr (mul_pos xp hp)
  have t2:t^2=h/x:=Real.sq_sqrt (div_pos hp xp).le
  have prod:x*t^2=h:=by rw [t2];field_simp
  have se:s=x*t := by
    change sqrt (x*h)=x*t
    rw [←Real.sqrt_sq (mul_pos xp tp).le]
    congr 1
    rw [mul_pow,t2];field_simp
  have st:s*t=h:=by rw [se];nlinarith only [prod]
  have cutoff:t≤1/2:=by
    have rat:h/x≤1/4 := (div_le_iff₀ xp).2 (by change h≤x/4 at cap;linarith only [cap])
    nlinarith only [sq_nonneg (t-1/2),t2,rat,tp]
  have room:|u|≤t/2:=by
    apply le_of_mul_le_mul_left _ st0
    apply small.trans
    nlinarith only [st,h2]
  have W0:0≤W:=by dsimp only [W];positivity
  have H:=true_cluster_atom_tilt hn tp.le cutoff room W0
  have pv:animalProbability u (room.trans (by linarith only [cutoff]))=p:=by
    apply Subtype.ext;change (1+(2*(p:ℝ)-1))/2=p;ring
  dsimp only at H
  rw [pv] at H
  have E:20*x*t^2-t*W/2= -20*h:=by dsimp only [W];nlinarith only [prod,st]
  have a0:0≤a:=mul_nonneg st0.le (abs_nonneg _)
  have Wj:W*|u|=80*a:=by dsimp only [W,a];ring
  have u2:x*u^2≤a:=by
    have uu:|u|≤t:=room.trans (by linarith only [tp])
    have h':=mul_le_mul_of_nonneg_right uu (abs_nonneg u)
    rw [←sq_abs u,pow_two]
    dsimp only [a];rw [se]
    exact (mul_le_mul_of_nonneg_left h' xp.le).trans_eq (by ring)
  let c:=fullVolumeMass critical n
  let y:=fullVolumeMass p n
  have cp:0<c:=(Real.exp_pos _).trans_le floor
  have yp:0≤y:=measureReal_nonneg
  have err1 : y≤exp (100*a)*c+2*exp (-20*h) := by
    apply H.1.trans
    rw [show (n:ℝ)=x from rfl,E,Wj]
    exact add_le_add (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (show 80*a≤100*a by linarith only [a0])) cp.le) le_rfl
  have err2 : c≤exp (100*a)*y+2*exp (-20*h) := by
    apply H.2.trans
    rw [show (n:ℝ)=x from rfl,E,Wj]
    exact add_le_add (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (show 80*a+20*x*u^2≤100*a by nlinarith only [u2])) yp) le_rfl
  have exp1:1≤exp (100*a) := by simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (show 0≤100*a by positivity)
  have diff:|y-c|≤(exp (100*a)-1)*c+2*exp (-20*h) := by
    rcases le_total c y with cy|yc
    · rw [abs_of_nonneg (sub_nonneg.mpr cy)];linarith only [err1]
    · rw [abs_of_nonpos (sub_nonpos.mpr yc)]
      have bound:=mul_le_mul_of_nonneg_left yc (sub_nonneg.mpr exp1)
      linarith only [err2,bound]
  have err:exp (-20*h)≤exp (-19*h)*c := by
    rw [show -20*h= -19*h+(-h) by ring,Real.exp_add]
    exact mul_le_mul_of_nonneg_left floor (Real.exp_pos _).le
  change |y/c-1|≤exp (100*a)-1+2*exp (-19*h)
  rw [div_sub_one cp.ne',abs_div,abs_of_pos cp]
  apply (div_le_iff₀ cp).2
  nlinarith only [diff,err]

/-- At every n with a known actual entropy floor this is a relative
limit of genuine, unregularized probabilities. -/
theorem entropy_ratio_limit {p:ℕ→Icc (0:ℝ) 1} {h:ℕ→ℝ}
    (hu:Tendsto h atTop atTop) (cap:∀ᶠ n:ℕ in atTop,h n≤(n:ℝ)/4)
    (floor:∀ᶠ n:ℕ in atTop,exp (-(h n))≤fullVolumeMass critical n)
    (scale:Tendsto (fun n:ℕ=>sqrt ((n:ℝ)*h n)*|2*(p n:ℝ)-1|) atTop (𝓝 0)) :
    Tendsto (fun n:ℕ=>fullVolumeMass (p n) n / fullVolumeMass critical n) atTop (𝓝 1) := by
  have arg:=scale.const_mul 100
  have z:Tendsto (fun n:ℕ=>100*(sqrt ((n:ℝ)*h n)*|2*(p n:ℝ)-1|)) atTop (𝓝 0) := by
    simpa only [mul_zero] using arg
  have a:Tendsto (fun n:ℕ=>exp (100*(sqrt ((n:ℝ)*h n)*|2*(p n:ℝ)-1|))-1) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,Real.exp_zero,sub_self] using (Real.continuous_exp.continuousAt.tendsto.comp z).sub_const 1
  have b:Tendsto (fun n:ℕ=>2*exp (-19*h n)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero] using
      (Real.tendsto_exp_atBot.comp (hu.const_mul_atTop_of_neg (by norm_num : (-19:ℝ)<0))).const_mul 2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (.of_forall fun _=>norm_nonneg _) _ (by simpa only [add_zero] using a.add b)
  filter_upwards [hu.eventually_ge_atTop 2,cap,floor,scale.eventually (eventually_lt_nhds zero_lt_one),
    eventually_gt_atTop (0:ℕ)] with n h c f s hn
  simpa only [Real.norm_eq_abs] using finite_entropy_ratio hn (p n) h c f s.le

#print axioms finite_entropy_ratio
#print axioms entropy_ratio_limit
end KiwiLean.R404.Triangular

/-! Genuine finite cluster tails at one critical parameter force
unregularized stability at sqrt(n) log(n) scale. No pointwise
first-difference or inverse-Fourier hypotheses remain. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped ENNReal Classical Topology
namespace KiwiLean.R404.Triangular
open KiwiLean.R398.Arm

theorem quasi_floor_from_finite_tail (p:Icc (0:ℝ) 1) (p0:0<(p:ℝ)) (p1:(p:ℝ)<1)
    {γ a B:ℝ} (gp:0<γ) (ap:0<a)
    (tail:∀n:ℕ,0<n → a*(n:ℝ)^(-γ)≤finiteClusterVolumeTail p n ∧
      finiteClusterVolumeTail p n≤B*(n:ℝ)^(-γ)) :
    ∃K:ℝ,0<K ∧ ∀ᶠ n:ℕ in atTop,exp (-K*(log (n:ℝ))^2)≤fullVolumeMass p n := by
  let ρ:ℝ:=1+γ
  have ρ0:0≤ρ := by dsimp only [ρ];linarith
  obtain ⟨M,M2,δ,dp,atoms⟩:=finite_size_positive_in_every_block p gp ap tail
  have block:∀ᶠ N:ℕ in atTop,∃j:ℕ,N≤j ∧ j≤M*N ∧ δ*(j:ℝ)^(-ρ)≤fullVolumeMass p j := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N Np
    obtain ⟨j,Nj,jM,h⟩:=atoms N Np
    have pos:0<(N:ℝ):=Nat.cast_pos.mpr Np
    have dec:(j:ℝ)^(-ρ)≤(N:ℝ)^(-ρ) := Real.rpow_le_rpow_of_nonpos pos (by exact_mod_cast Nj) (neg_nonpos.mpr ρ0)
    refine ⟨j,Nj,jM.le,(mul_le_mul_of_nonneg_left dec dp.le).trans ?_⟩
    rw [Real.rpow_neg pos.le,←div_eq_mul_inv,div_le_iff₀ (Real.rpow_pos_of_pos pos ρ),mul_comm]
    exact h
  exact IntervalSmoothing.quasipolynomial_floor (fun _=>measureReal_nonneg)
    (positive_exact_mass p p0 p1 (by decide : 0<1))
    (fun _ _ ha hb=>AnimalJoin.cluster_supermultiplicative p ha hb) ρ0 dp (by omega : 0<M) block

theorem true_central_of_two_sided_tail {p:ℕ→Icc (0:ℝ) 1}
    (scale:Tendsto (fun n:ℕ=>sqrt (n:ℝ)*log (n:ℝ)*|2*(p n:ℝ)-1|) atTop (𝓝 0))
    {γ a B:ℝ} (gp:0<γ) (ap:0<a)
    (tail:∀n:ℕ,0<n → a*(n:ℝ)^(-γ)≤finiteClusterVolumeTail critical n ∧
      finiteClusterVolumeTail critical n≤B*(n:ℝ)^(-γ)) :
    Tendsto (fun n:ℕ=>fullVolumeMass (p n) n / fullVolumeMass critical n) atTop (𝓝 1) := by
  obtain ⟨K,Kp,floor⟩:=quasi_floor_from_finite_tail critical (by norm_num [critical]) (by norm_num [critical]) gp ap tail
  let h (n:ℕ):=K*(log (n:ℝ))^2
  have logtop:Tendsto (fun n:ℕ=>log (n:ℝ)) atTop atTop:=Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have top:Tendsto h atTop atTop := by
    simpa only [h,pow_two] using (logtop.atTop_mul_atTop₀ logtop).const_mul_atTop Kp
  have little:Tendsto (fun n:ℕ=>h n/(n:ℝ)) atTop (𝓝 0) := by
    have g: Tendsto (fun x:ℝ=>(log x)^2/x) atTop (𝓝 0) := by
      simpa only [Real.rpow_two,Real.rpow_one] using
        (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero
    simpa only [h,Function.comp_apply,mul_div_assoc,mul_zero] using (g.comp tendsto_natCast_atTop_atTop).const_mul K
  have cap:∀ᶠ n:ℕ in atTop,h n≤(n:ℝ)/4 := by
    filter_upwards [little.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1/4)),eventually_gt_atTop (0:ℕ)] with n hr hn
    have xx:0<(n:ℝ):=by exact_mod_cast hn
    have L: h n≤(1/4)*(n:ℝ) := (div_le_iff₀ xx).mp hr.le
    linarith only [L]
  apply entropy_ratio_limit top cap (by simpa only [h,neg_mul] using floor)
  have eq(n:ℕ):sqrt ((n:ℝ)*h n)*|2*(p n:ℝ)-1|=sqrt K*(sqrt (n:ℝ)*log (n:ℝ)*|2*(p n:ℝ)-1|) := by
    dsimp only [h];rw [Real.sqrt_mul (Nat.cast_nonneg _),Real.sqrt_mul Kp.le,Real.sqrt_sq (Real.log_natCast_nonneg n)];ring
  simpa only [eq,mul_zero] using scale.const_mul (sqrt K)

#print axioms quasi_floor_from_finite_tail
#print axioms true_central_of_two_sided_tail
end KiwiLean.R404.Triangular

```
