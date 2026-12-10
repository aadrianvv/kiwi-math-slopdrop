module

public import KiwiLean.Wave9_6MatchingComponents
import Mathlib.Tactic.FinCases
import Mathlib.Logic.Equiv.Basic

/-! Finite robust classification of the monochromatic component labels.
The local bound on disjoint-label partners replaces the asymptotic
weak-limit argument. -/
@[expose] public section
namespace KiwiLean.Wave9_6
open Finset
noncomputable section
variable {V Λ : Type*} [Fintype V] [DecidableEq V] [DecidableEq Λ]

/-- Coordinates shared by the two label triples. -/
def agree (x y : Fin 3→Λ) : Finset (Fin 3) :=
  univ.filter fun i => x i=y i

@[simp] theorem mem_agree {x y : Fin 3→Λ} {i : Fin 3} :
    i∈agree x y ↔ x i=y i := by simp [agree]

/-- Two label triples meet if they share a monochromatic component. -/
def meet (x y : Fin 3→Λ) : Prop := (agree x y).Nonempty

instance meetDecidable : DecidableRel (@meet Λ _) :=
  fun x y => inferInstanceAs (Decidable ((agree x y).Nonempty))

theorem meet_iff {x y : Fin 3→Λ} :
    meet x y ↔ x 0=y 0 ∨ x 1=y 1 ∨ x 2=y 2 := by
  constructor
  · rintro ⟨i,hi⟩
    have he := mem_agree.mp hi
    fin_cases i
    · exact Or.inl he
    · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr he)
  · rintro (h | h | h)
    · exact ⟨0,mem_agree.mpr h⟩
    · exact ⟨1,mem_agree.mpr h⟩
    · exact ⟨2,mem_agree.mpr h⟩

/-- Local bound on partners sharing no label. -/
def LabelBound (L : V→Fin 3→Λ) (b : ℕ) : Prop :=
  ∀ x, (univ.filter fun y => ¬meet (L y) (L x)).card≤b

omit [DecidableEq V] in
private theorem keep_meeting (L : V→Fin 3→Λ) {b : ℕ} (hL : LabelBound L b)
    (S : Finset V) (v : V) :
    S.card≤(S.filter fun x => meet (L x) (L v)).card+b := by
  have h := card_filter_add_card_filter_not (s := S) (fun x => meet (L x) (L v))
  have hsub : S.filter (fun y => ¬meet (L y) (L v)) ⊆ univ.filter (fun y => ¬meet (L y) (L v)) :=
    filter_subset_filter _ (subset_univ _)
  have hb := (card_le_card hsub).trans (hL v)
  omega

omit [Fintype V] [DecidableEq V] in
private theorem agree_two_common {x y z : Fin 3→Λ} {i : Fin 3}
    (hxy : x≠y) (hi : i∈agree x y)
    (hx : 2≤(agree z x).card) (hy : 2≤(agree z y).card) : z i=x i := by
  by_contra h
  have hie := mem_agree.mp hi
  have hx' : i∉agree z x := fun hm => h (mem_agree.mp hm)
  have hy' : i∉agree z y := fun hm => h ((mem_agree.mp hm).trans hie.symm)
  have he (S : Finset (Fin 3)) (hs : i∉S) (hc : 2≤S.card) :
      S=(univ : Finset (Fin 3)).erase i := by
    have hsub : S⊆(univ : Finset (Fin 3)).erase i := by
      intro j hj
      exact mem_erase.mpr ⟨fun he => hs (he ▸ hj),mem_univ _⟩
    have hcard : ((univ : Finset (Fin 3)).erase i).card=2 := by
      rw [card_erase_of_mem (mem_univ i)]
      decide
    exact eq_of_subset_of_card_le hsub (hcard.symm ▸ hc)
  have hX := he _ hx' hx
  have hY := he _ hy' hy
  apply hxy
  funext j
  by_cases hij : j=i
  · exact hij.symm ▸ hie
  have hj := mem_erase.mpr ⟨hij,mem_univ j⟩
  exact (mem_agree.mp (hX ▸ hj : j∈agree z x)).symm.trans
    (mem_agree.mp (hY ▸ hj : j∈agree z y))

omit [DecidableEq V] in
/-- Either one label is near-universal, or there is a pair of triples
sharing exactly one coordinate. -/
theorem near_universal_or_single [Nonempty V] (L : V→Fin 3→Λ) {b : ℕ}
    (hL : LabelBound L b) :
    (∃ (i : Fin 3) (a : Λ), Fintype.card V≤(univ.filter fun x => L x i=a).card+2*b) ∨
      (∃ x y : V, (agree (L x) (L y)).card=1) := by
  classical
  by_cases hs : ∃ x y : V, (agree (L x) (L y)).card=1
  · exact Or.inr hs
  apply Or.inl
  have ht (x y : V) (h : meet (L x) (L y)) : 2≤(agree (L x) (L y)).card := by
    have he := card_pos.mpr h
    have hn : (agree (L x) (L y)).card≠1 := fun e => hs ⟨x,y,e⟩
    omega
  by_cases htxy : ∃ x y : V, L x≠L y ∧ meet (L x) (L y)
  · obtain ⟨x,y,hxy,⟨i,hi⟩⟩ := htxy
    let X := (univ : Finset V).filter fun z => meet (L z) (L x)
    let Y := X.filter fun z => meet (L z) (L y)
    refine ⟨i,L x i,?_⟩
    have hX : Fintype.card V≤X.card+b := by
      simpa only [X,card_univ] using keep_meeting L hL univ x
    have hY : X.card≤Y.card+b := by
      simpa only [Y] using keep_meeting L hL X y
    have hsub : Y⊆univ.filter (fun z => L z i=L x i) := by
      intro z hz
      obtain ⟨hzX,hzy⟩ := mem_filter.mp hz
      have hzx := (mem_filter.mp hzX).2
      exact mem_filter.mpr ⟨mem_univ _,agree_two_common hxy hi (ht z x hzx) (ht z y hzy)⟩
    have hc := card_le_card hsub
    omega
  · let x : V := Classical.choice inferInstance
    refine ⟨0,L x 0,?_⟩
    have hc := keep_meeting L hL univ x
    have hsub : (univ.filter fun z => meet (L z) (L x)) ⊆ univ.filter (fun z => L z 0=L x 0) := by
      intro z hz
      have e : L z=L x := by
        by_contra h
        exact htxy ⟨z,x,h,(mem_filter.mp hz).2⟩
      rw [mem_filter]
      exact ⟨mem_univ _,congrFun e _⟩
    have raw := card_le_card hsub
    rw [card_univ] at hc
    omega


/-- The four possible label types of the split pattern. -/
def SplitLabelPattern (L : V→Fin 3→Λ) (S : Finset V) : Prop :=
  ∃ a a' b b' c c' : Λ, a≠a' ∧ b≠b' ∧ c≠c' ∧
    ∀ x∈S,
      (L x 0=a ∧ L x 1=b ∧ L x 2=c) ∨
      (L x 0=a ∧ L x 1=b' ∧ L x 2=c') ∨
      (L x 0=a' ∧ L x 1=b ∧ L x 2=c') ∨
      (L x 0=a' ∧ L x 1=b' ∧ L x 2=c)

/-- Every retained vertex contains at least two of three main labels. -/
def ThreeLabelPattern (L : V→Fin 3→Λ) (S : Finset V) : Prop :=
  ∃ a b c : Λ, ∀ x∈S,
    (L x 0=a ∧ L x 1=b) ∨ (L x 0=a ∧ L x 2=c) ∨ (L x 1=b ∧ L x 2=c)

/-- A label common to every retained vertex. -/
def UniversalLabelPattern (L : V→Fin 3→Λ) (S : Finset V) : Prop :=
  ∃ (i : Fin 3) (a : Λ), ∀ x∈S, L x i=a

/-- An explicit classification after a witness pair with just the first
coordinate in common. Only four local losses are needed. -/
theorem first_coordinate_classification (L : V→Fin 3→Λ) {b : ℕ}
    (hL : LabelBound L b) (u v : V)
    (huv0 : L u 0=L v 0) (huv1 : L u 1≠L v 1) (huv2 : L u 2≠L v 2) :
    ∃ S : Finset V, Fintype.card V≤S.card+4*b ∧
      (UniversalLabelPattern L S ∨ SplitLabelPattern L S ∨ ThreeLabelPattern L S) := by
  classical
  let S₀ := (univ : Finset V).filter fun x => meet (L x) (L u)
  let S := S₀.filter fun x => meet (L x) (L v)
  have hS₁ : Fintype.card V≤S₀.card+b := by
    simpa only [S₀,card_univ] using keep_meeting L hL univ u
  have hS₂ : S₀.card≤S.card+b := keep_meeting L hL S₀ v
  have hS : Fintype.card V≤S.card+2*b := by omega
  let a := L u 0
  let l := L u 1
  let l' := L v 1
  let r := L u 2
  let r' := L v 2
  let X := S.filter fun x => L x 0≠a ∧ L x 1=l ∧ L x 2=r'
  let Y := S.filter fun x => L x 0≠a ∧ L x 1=l' ∧ L x 2=r
  have outside_class (x : V) (hx : x∈S) (ha : L x 0≠a) : x∈X ∨ x∈Y := by
    have hu := meet_iff.mp (mem_filter.mp (mem_filter.mp hx).1).2
    have hv := meet_iff.mp (mem_filter.mp hx).2
    change L x 0≠L u 0 at ha
    rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv
    all_goals try exact (ha hu).elim
    all_goals try exact (ha (hv.trans huv0.symm)).elim
    · exact (huv1 (hu.symm.trans hv)).elim
    · exact Or.inl (mem_filter.mpr ⟨hx,ha,hu,hv⟩)
    · exact Or.inr (mem_filter.mpr ⟨hx,ha,hv,hu⟩)
    · exact (huv2 (hu.symm.trans hv)).elim
  have single_branch (B : Finset V) (hB : B⊆S) (hsmall : B.card≤b) (s t : Λ)
      (hrest : ∀ x∈S\B, L x 0≠a → L x 1=s ∧ L x 2=t) :
      ∃ R : Finset V, Fintype.card V≤R.card+4*b ∧
        (UniversalLabelPattern L R ∨ SplitLabelPattern L R ∨ ThreeLabelPattern L R) := by
    let S' := S\B
    have hS' : Fintype.card V≤S'.card+3*b := by
      have h : S'.card+B.card=S.card := card_sdiff_add_card_eq_card hB
      omega
    by_cases hx : ∃ x∈S', L x 0≠a
    · obtain ⟨x,hx,hxa⟩ := hx
      obtain ⟨hxs,hxt⟩ := hrest x hx hxa
      let R := S'.filter fun y => meet (L y) (L x)
      have hR : S'.card≤R.card+b := keep_meeting L hL S' x
      refine ⟨R,by omega,Or.inr (Or.inr ⟨a,s,t,?_⟩)⟩
      intro y hy
      by_cases hya : L y 0=a
      · rcases meet_iff.mp (mem_filter.mp hy).2 with h | h | h
        · exact (hxa (h.symm.trans hya)).elim
        · exact Or.inl ⟨hya,h.trans hxs⟩
        · exact Or.inr (Or.inl ⟨hya,h.trans hxt⟩)
      · exact Or.inr (Or.inr (hrest y (mem_filter.mp hy).1 hya))
    · exact ⟨S',by omega,Or.inl ⟨0,a,fun x hx' => by
        by_contra h; exact hx ⟨x,hx',h⟩⟩⟩
  by_cases hXs : X.card≤b
  · apply single_branch X (filter_subset _ _) hXs l' r
    intro x hx hxa
    rcases outside_class x (mem_sdiff.mp hx).1 hxa with h | h
    · exact ((mem_sdiff.mp hx).2 h).elim
    · exact (mem_filter.mp h).2.2
  · by_cases hYs : Y.card≤b
    · apply single_branch Y (filter_subset _ _) hYs l r'
      intro x hx hxa
      rcases outside_class x (mem_sdiff.mp hx).1 hxa with h | h
      · exact (mem_filter.mp h).2.2
      · exact ((mem_sdiff.mp hx).2 h).elim
    · obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0<X.card)
      have hYMeet := keep_meeting L hL Y x
      obtain ⟨y,hy⟩ := card_pos.mp (by omega : 0<(Y.filter fun z => meet (L z) (L x)).card)
      obtain ⟨hyY,hmeet⟩ := mem_filter.mp hy
      obtain ⟨hxa,hxl,hxr⟩ := (mem_filter.mp hx).2
      obtain ⟨hya,hyl,hyr⟩ := (mem_filter.mp hyY).2
      have hll : l≠l' := huv1
      have hrr : r≠r' := huv2
      let a' := L x 0
      have hyaa : L y 0=a' := by
        rcases meet_iff.mp hmeet with h | h | h
        · exact h
        · exact (hll (hxl.symm.trans (h.symm.trans hyl))).elim
        · exact (hrr (hyr.symm.trans (h.trans hxr))).elim
      let R₀ := S.filter fun z => meet (L z) (L x)
      let R := R₀.filter fun z => meet (L z) (L y)
      have hR₀ : S.card≤R₀.card+b := keep_meeting L hL S x
      have hR : R₀.card≤R.card+b := keep_meeting L hL R₀ y
      refine ⟨R,by omega,Or.inr (Or.inl ⟨a,a',l,l',r,r',Ne.symm hxa,hll,hrr,?_⟩)⟩
      intro z hz
      have hzS : z∈S := (mem_filter.mp (mem_filter.mp hz).1).1
      have hzx := meet_iff.mp (mem_filter.mp (mem_filter.mp hz).1).2
      have hzy := meet_iff.mp (mem_filter.mp hz).2
      by_cases hza : L z 0=a
      · rcases hzx with hx0 | hx1 | hx2 <;> rcases hzy with hy0 | hy1 | hy2
        all_goals try exact (hxa (hx0.symm.trans hza)).elim
        all_goals try exact (hya (hy0.symm.trans hza)).elim
        · exact (hll (hxl.symm.trans (hx1.symm.trans (hy1.trans hyl)))).elim
        · exact Or.inl ⟨hza,hx1.trans hxl,hy2.trans hyr⟩
        · exact Or.inr (Or.inl ⟨hza,hy1.trans hyl,hx2.trans hxr⟩)
        · exact (hrr (hyr.symm.trans (hy2.symm.trans (hx2.trans hxr)))).elim
      · rcases outside_class z hzS hza with hzX | hzY
        · obtain ⟨_,hzl,hzr⟩ := (mem_filter.mp hzX).2
          refine Or.inr (Or.inr (Or.inl ⟨?_,hzl,hzr⟩))
          rcases hzy with h | h | h
          · exact h.trans hyaa
          · exact (hll (hzl.symm.trans (h.trans hyl))).elim
          · exact (hrr (hyr.symm.trans (h.symm.trans hzr))).elim
        · obtain ⟨_,hzl,hzr⟩ := (mem_filter.mp hzY).2
          refine Or.inr (Or.inr (Or.inr ⟨?_,hzl,hzr⟩))
          rcases hzx with h | h | h
          · exact h
          · exact (hll (hxl.symm.trans (h.symm.trans hzl))).elim
          · exact (hrr (hzr.symm.trans (h.trans hxr))).elim

#print axioms first_coordinate_classification


omit [Fintype V] [DecidableEq V] in
private theorem meet_reindex (σ : Equiv.Perm (Fin 3)) (s t : Fin 3→Λ) :
    meet (s ∘ σ) (t ∘ σ) ↔ meet s t := by
  constructor
  · rintro ⟨i,hi⟩
    have hh := mem_agree.mp hi
    exact ⟨σ i,mem_agree.mpr hh⟩
  · rintro ⟨i,hi⟩
    refine ⟨σ.symm i,mem_agree.mpr ?_⟩
    simpa using (mem_agree.mp hi)

/-- Retaining all but 4b vertices suffices for one of the three label patterns
after a possible permutation of the colours. -/
theorem finite_label_classification [Nonempty V] (L : V→Fin 3→Λ)
    {b : ℕ} (hL : LabelBound L b) :
    ∃ (σ : Equiv.Perm (Fin 3)) (S : Finset V), Fintype.card V≤S.card+4*b ∧
      (UniversalLabelPattern (fun x => L x ∘ σ) S ∨
       SplitLabelPattern (fun x => L x ∘ σ) S ∨ ThreeLabelPattern (fun x => L x ∘ σ) S) := by
  rcases near_universal_or_single L hL with ⟨i,a,h⟩ | ⟨x,y,h⟩
  · refine ⟨Equiv.refl _, univ.filter (fun x => L x i=a),by omega,Or.inl ⟨i,a,?_⟩⟩
    intro z hz
    exact (mem_filter.mp hz).2
  · obtain ⟨i,hi⟩ := card_eq_one.mp h
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 i
    have hσ : σ 0=i := Equiv.swap_apply_left _ _
    let L' (x : V) := L x ∘ σ
    have hb' : LabelBound L' b := by
      intro z
      simpa only [L',meet_reindex] using hL z
    have heq : L' x 0=L' y 0 := by
      change L x (σ 0)=L y (σ 0)
      rw [hσ,←mem_agree,hi]
      simp
    have hne (j : Fin 3) (hj : j≠0) : L' x j≠L' y j := by
      intro hz
      have hh : σ j∈agree (L x) (L y) := mem_agree.mpr hz
      rw [hi,mem_singleton,← hσ] at hh
      exact hj (σ.injective hh)
    obtain ⟨S,hS,hP⟩ := first_coordinate_classification L' hb' x y heq
      (hne 1 (by decide)) (hne 2 (by decide))
    exact ⟨σ,S,hS,hP⟩

/-- A label of a vertex is the vertex set of its component in that colour. -/
def componentLabel (G : ColourGraph V) (x : V) (c : Fin 3) : Set V :=
  (ColourComponent.mk c x).carrier G

omit [DecidableEq V] [Fintype V] [DecidableEq Λ] in
theorem componentLabel_iff (G : ColourGraph V) (x y : V) (c : Fin 3) :
    componentLabel G x c=componentLabel G y c ↔ y∈componentLabel G x c := by
  constructor
  · intro he
    rw [he]
    exact (ColourComponent.mk c y).root_mem
  · intro h
    exact ColourComponent.same_carrier rfl h (ColourComponent.mk c y).root_mem

omit [DecidableEq Λ] in
/-- A missing-neighbour bound is a bound on disjoint component labels. -/
theorem component_labels_bounded (G : ColourGraph V) {b : ℕ}
    (hb : G.HasMissingBound b) :
    @LabelBound V (Set V) _ (Classical.decEq (Set V)) (componentLabel G) b := by
  let : DecidableEq (Set V) := Classical.decEq _
  intro x
  refine (card_le_card (t := G.missing x) ?_).trans (hb x)
  intro y hy
  have hmeet : ¬meet (componentLabel G y) (componentLabel G x) := (mem_filter.mp hy).2
  refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
  · intro he
    subst y
    exact hmeet ⟨0,mem_agree.mpr rfl⟩
  · cases he : G.colour x y with
    | none => rfl
    | some c =>
      have h : y∈componentLabel G x c := Relation.ReflTransGen.single he
      exact (hmeet ⟨c,mem_agree.mpr ((componentLabel_iff G x y c).mpr h).symm⟩).elim

omit [DecidableEq Λ] in
/-- The robust three-way classification for actual monochromatic components
with explicit loss at most 4b. -/
theorem reduced_graph_label_patterns [Nonempty V] (G : ColourGraph V) {b : ℕ}
    (hb : G.HasMissingBound b) :
    ∃ (σ : Equiv.Perm (Fin 3)) (S : Finset V), Fintype.card V≤S.card+4*b ∧
      (UniversalLabelPattern (fun x => componentLabel G x ∘ σ) S ∨
       SplitLabelPattern (fun x => componentLabel G x ∘ σ) S ∨
       ThreeLabelPattern (fun x => componentLabel G x ∘ σ) S) := by
  classical
  exact finite_label_classification (componentLabel G) (component_labels_bounded G hb)

#print axioms finite_label_classification
#print axioms reduced_graph_label_patterns

#print axioms near_universal_or_single
end
end KiwiLean.Wave9_6
