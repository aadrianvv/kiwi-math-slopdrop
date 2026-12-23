# R404 · exact animal gluing on the triangular lattice

**New unconditional component, not the full ranked Stauffer profile.** At every Bernoulli parameter p∈[0,1] and any positive n,m, if q_p(n)=Pr_p(|C(0)|=n) for the actual site cluster, then

`q_p(n) q_p(m) ≤ m q_p(n+m)`.

The left and right n/m-site animals are joined by a single certified horizontal adjacency between an easternmost and a translated westernmost vertex. Their sites occupy strictly separated columns and are disjoint; the joined exterior *vertex* boundary is contained in the union of the two prior boundaries, so its Bernoulli probability monomial dominates their product even at p=0,1. The n/m column split is unique since either of two incompatible candidate halves would force two vertices with mutually reversed strict first-coordinate inequalities. The translated choice of the original right root then has exactly m possible marks, giving an explicit injection into the product of joined animals with Fin m. Empty columns are not a hidden uniqueness assumption. Summing the true cluster atom decomposition gives the inequality. The proof does not assume criticality, the GPS limit, percolation estimates, or a proposed universal profile.

## Kernel receipt

Lean 4.35.0 using `-j1 -DwarningAsError=true --error=hasSorry --stdin`, exit 0. Standalone input SHA256 `67f1d0e5ac4f7cbb5b5e89ba971d17948596ba3ff751abdddcd7059b94b2f422`, literal input below. It imports the previously strictly independently replayed `Dec23AnimalCentral` at b775e1da and takes verbatim three native spatial-translation lemmas from TriangularArmTranslation. The usual direct module layout is `formalization/KiwiLean/R404/{Dec23AnimalJoinGeometry,Dec23AnimalJoinProbability}.lean` at commit `94fc39ca312b1fba385b549de40b1438a5cabd67`. No stub, extra axiom, or synthetic prior.

```text
'KiwiLean.R404.Triangular.AnimalJoin.touching' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.AnimalJoin.unique_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.AnimalJoin.encode_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.AnimalJoin.boundary_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.AnimalJoin.cluster_supermultiplicative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

```lean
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
```
