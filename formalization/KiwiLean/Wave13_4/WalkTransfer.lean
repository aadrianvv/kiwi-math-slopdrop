import KiwiLean.Wave13_4.Walks

/-! The degree-preserving first-return and last-departure bijections, and the walk series. -/

namespace KiwiLean.Wave13_4

structure ExcursionPieces (k : ℕ) where
  up : PopLetter
  middle : List PopLetter
  down : PopLetter
  tail : List PopLetter
  afterUp : PopState k
  beforeDown : PopState k
  afterDown : PopState k

def ExcursionPieces.word {k : ℕ} (a : ExcursionPieces k) : List PopLetter :=
  a.up :: (a.middle ++ a.down :: a.tail)

def ExcursionPieces.Valid {k : ℕ} (s t : PopState k) (a : ExcursionPieces k) : Prop :=
  isUp a.up = true ∧ isUp a.down = false ∧
  walkHeight 0 a.middle = some 0 ∧ walkHeight 0 a.tail = some 0 ∧
  popStep s a.up = some a.afterUp ∧ popRun a.afterUp a.middle = some a.beforeDown ∧
  popStep a.beforeDown a.down = some a.afterDown ∧ popRun a.afterDown a.tail = some t

theorem ExcursionPieces.valid_word {k : ℕ} {s t : PopState k} {a : ExcursionPieces k}
    (h : a.Valid s t) :
    a.word ≠ [] ∧ walkHeight 0 a.word = some 0 ∧ popRun s a.word = some t := by
  obtain ⟨hu,hd,hm,hr,hup,hmid,hdown,htail⟩ := h
  refine ⟨List.cons_ne_nil _ _,first_return_join hu hd hm hr,?_⟩
  simp [ExcursionPieces.word,popRun_append,popRun,hup,hmid,hdown,htail]

theorem ExcursionPieces.up_degree {k : ℕ} {s t : PopState k} {a : ExcursionPieces k}
    (h : a.Valid s t) : upCount a.word = 1 + upCount a.middle + upCount a.tail := by
  unfold ExcursionPieces.word upCount
  simp only [List.countP_cons,h.1,ite_true,List.countP_append,h.2.1,
    Bool.false_eq_true,ite_false]
  omega

theorem ExcursionPieces.of_word_exists {k : ℕ} {s t : PopState k} {w : List PopLetter}
    (hne : w ≠ []) (hh : walkHeight 0 w = some 0) (hr : popRun s w = some t) :
    ∃ a : ExcursionPieces k, a.Valid s t ∧ a.word = w := by
  obtain ⟨u,m,d,r,rfl,hu,hd,hm,hr0⟩ := first_return_exists w hne hh
  rw [popRun] at hr
  simp_rw [popRun_append] at hr
  cases hu0 : popStep s u with
  | none => simp [hu0] at hr
  | some p =>
    simp only [hu0,Option.bind_some] at hr
    cases hm0 : popRun p m with
    | none => simp [hm0] at hr
    | some q =>
      simp only [hm0,Option.bind_some,popRun] at hr
      cases hd0 : popStep q d with
      | none => simp [hd0] at hr
      | some v =>
        simp only [hd0,Option.bind_some] at hr
        exact ⟨⟨u,m,d,r,p,q,v⟩,⟨hu,hd,hm,hr0,hu0,hm0,hd0,hr⟩,rfl⟩

theorem ExcursionPieces.word_injective {k : ℕ} {s t : PopState k} {a b : ExcursionPieces k}
    (ha : a.Valid s t) (hb : b.Valid s t) (he : a.word = b.word) : a = b := by
  obtain ⟨u,m,d,r,p,q,v⟩ := a
  obtain ⟨u',m',d',r',p',q',v'⟩ := b
  obtain ⟨_,ad,am,_,ap,aq,av,_⟩ := ha
  obtain ⟨_,bd,bm,_,bp,bq,bv,_⟩ := hb
  obtain ⟨rfl,he⟩ := List.cons.inj he
  obtain ⟨rfl,rfl,rfl⟩ := first_contact_unique 0 he ad bd am bm
  simp only at ap aq av bp bq bv
  have ep : p = p' := Option.some.inj (ap.symm.trans bp)
  subst p'
  have eq : q = q' := Option.some.inj (aq.symm.trans bq)
  subst q'
  have ev : v = v' := Option.some.inj (av.symm.trans bv)
  subst v'
  rfl

/-- First-return decomposition with all three intermediate automaton
states and both labeled transitions accounted for. -/
noncomputable def excursionPiecesEquiv {k : ℕ} (s t : PopState k) :
    {a : ExcursionPieces k // a.Valid s t} ≃
      {w : List PopLetter // w ≠ [] ∧ walkHeight 0 w = some 0 ∧ popRun s w = some t} :=
  Equiv.ofBijective
    (fun a => ⟨a.val.word,a.val.valid_word a.property⟩)
    ⟨fun a b hab => Subtype.ext (ExcursionPieces.word_injective a.property b.property
      (congrArg Subtype.val hab)),
    fun w => by
      obtain ⟨a,ha,he⟩ := ExcursionPieces.of_word_exists w.property.1 w.property.2.1 w.property.2.2
      exact ⟨⟨a,ha⟩,Subtype.ext he⟩⟩

end KiwiLean.Wave13_4

namespace KiwiLean.Wave13_4

structure PrefixPieces (k : ℕ) where
  middle : List PopLetter
  up : PopLetter
  tail : List PopLetter
  beforeUp : PopState k
  afterUp : PopState k

def PrefixPieces.word {k : ℕ} (a : PrefixPieces k) : List PopLetter :=
  a.middle ++ a.up :: a.tail

def PrefixPieces.Valid {k : ℕ} (s t : PopState k) (e : ℕ) (a : PrefixPieces k) : Prop :=
  isUp a.up = true ∧ walkHeight 0 a.middle = some 0 ∧ walkHeight 0 a.tail = some e ∧
  popRun s a.middle = some a.beforeUp ∧ popStep a.beforeUp a.up = some a.afterUp ∧
  popRun a.afterUp a.tail = some t

theorem PrefixPieces.valid_word {k : ℕ} {s t : PopState k} {e : ℕ} {a : PrefixPieces k}
    (h : a.Valid s t e) :
    walkHeight 0 a.word = some (e+1) ∧ popRun s a.word = some t := by
  obtain ⟨hu,hm,hr,hmid,hup,htail⟩ := h
  have hh : walkHeight 1 a.tail = some (e+1) := walkHeight_shift 1 _ hr
  constructor
  · simp [PrefixPieces.word,walkHeight_append,hm,hu,walkHeight,hh]
  · simp [PrefixPieces.word,popRun_append,popRun,hup,hmid,htail]

theorem PrefixPieces.up_degree {k : ℕ} {s t : PopState k} {e : ℕ} {a : PrefixPieces k}
    (h : a.Valid s t e) : upCount a.word = 1 + upCount a.middle + upCount a.tail := by
  unfold PrefixPieces.word upCount
  simp only [List.countP_cons,h.1,ite_true,List.countP_append]
  omega

theorem PrefixPieces.of_word_exists {k : ℕ} {s t : PopState k} {e : ℕ} {w : List PopLetter}
    (hh : walkHeight 0 w = some (e+1)) (hr : popRun s w = some t) :
    ∃ a : PrefixPieces k, a.Valid s t e ∧ a.word = w := by
  obtain ⟨m,u,r,rfl,hm,hu,hr0⟩ := last_departure_exists w (by omega) hh
  have hr0' : walkHeight 0 r = some e := by simpa using hr0
  rw [popRun_append] at hr
  cases hm0 : popRun s m with
  | none => simp [hm0] at hr
  | some p =>
    simp only [hm0,Option.bind_some,popRun] at hr
    cases hu0 : popStep p u with
    | none => simp [hu0] at hr
    | some q =>
      simp only [hu0,Option.bind_some] at hr
      exact ⟨⟨m,u,r,p,q⟩,⟨hu,hm,hr0',hm0,hu0,hr⟩,rfl⟩

theorem PrefixPieces.word_injective {k : ℕ} {s t : PopState k} {e : ℕ} {a b : PrefixPieces k}
    (ha : a.Valid s t e) (hb : b.Valid s t e) (he : a.word = b.word) : a = b := by
  obtain ⟨m,u,r,p,q⟩ := a
  obtain ⟨m',u',r',p',q'⟩ := b
  obtain ⟨au,am,ar,ap,aq,_⟩ := ha
  obtain ⟨bu,bm,br,bp,bq,_⟩ := hb
  obtain ⟨rfl,rfl,rfl⟩ := last_departure_unique he am bm au bu ar br
  have ep : p = p' := Option.some.inj (ap.symm.trans bp)
  subst p'
  have eq : q = q' := Option.some.inj (aq.symm.trans bq)
  subst q'
  rfl

/-- Last-departure decomposition, including its automaton states, for every
strictly positive final height. -/
noncomputable def prefixPiecesEquiv {k : ℕ} (s t : PopState k) (e : ℕ) :
    {a : PrefixPieces k // a.Valid s t e} ≃
      {w : List PopLetter // walkHeight 0 w = some (e+1) ∧ popRun s w = some t} :=
  Equiv.ofBijective
    (fun a => ⟨a.val.word,a.val.valid_word a.property⟩)
    ⟨fun a b hab => Subtype.ext (PrefixPieces.word_injective a.property b.property
      (congrArg Subtype.val hab)),
    fun w => by
      obtain ⟨a,ha,he⟩ := PrefixPieces.of_word_exists w.property.1 w.property.2
      exact ⟨⟨a,ha⟩,Subtype.ext he⟩⟩

end KiwiLean.Wave13_4

namespace KiwiLean.Wave13_4

/-- The nonzero-degree excursion coefficient is counted by first-return
pieces; their two internal degrees add up to n. -/
noncomputable def excursionDegreeEquiv {k : ℕ} (s t : PopState k) (n : ℕ) :
    {a : ExcursionPieces k // a.Valid s t ∧ upCount a.middle + upCount a.tail = n} ≃
      {w : List PopLetter // w ∈ countWords true (n+1) s t} :=
  Equiv.ofBijective
    (fun a => ⟨a.val.word, by
      have ⟨_,hh,hr⟩ := a.val.valid_word a.property.1
      apply (mem_countWords_iff true (n+1) s t _).mpr
      refine ⟨?_, hr, hh⟩
      have h := a.val.up_degree a.property.1
      have hn := a.property.2
      omega⟩)
    ⟨fun a b hab => Subtype.ext (ExcursionPieces.word_injective a.property.1 b.property.1
      (congrArg Subtype.val hab)),
    fun w => by
      obtain ⟨hn,hr,hh⟩ := (mem_countWords_iff true (n+1) s t _).mp w.property
      have hne : w.val ≠ [] := by
        intro hz
        rw [hz] at hn
        simp [upCount] at hn
      obtain ⟨a,ha,he⟩ := ExcursionPieces.of_word_exists hne hh hr
      have hd := a.up_degree ha
      rw [he,hn] at hd
      exact ⟨⟨a,ha,by omega⟩,Subtype.ext he⟩⟩

/-- The factor indexed by the intermediate states and the two terms
of the up-degree split in the excursion convolution. -/
abbrev TransitionChoice {k : ℕ} (up : Bool) (s t : PopState k) :=
  {l : PopLetter // isUp l = up ∧ popStep s l = some t}

abbrev ExcursionProduct {k : ℕ} (s t : PopState k) (n : ℕ) :=
  Σ ab : {ab : ℕ × ℕ // ab.1 + ab.2 = n}, Σ p : PopState k, Σ q : PopState k,
    Σ v : PopState k,
    TransitionChoice true s p ×
      {w : List PopLetter // w ∈ countWords true ab.val.1 p q} ×
      TransitionChoice false q v ×
      {w : List PopLetter // w ∈ countWords true ab.val.2 v t}

set_option maxHeartbeats 1500000 in
/-- A weight-preserving first-return split is exactly a choice from each
of the four factors in the corresponding finite convolution term. -/
noncomputable def excursionProductEquiv {k : ℕ} (s t : PopState k) (n : ℕ) :
    {a : ExcursionPieces k // a.Valid s t ∧ upCount a.middle + upCount a.tail = n} ≃
      ExcursionProduct s t n := by
  let f : {a : ExcursionPieces k // a.Valid s t ∧ upCount a.middle + upCount a.tail = n} →
      ExcursionProduct s t n := fun ⟨a,ha,hn⟩ =>
    ⟨⟨(upCount a.middle, upCount a.tail),hn⟩,a.afterUp,a.beforeDown,a.afterDown,
      ⟨a.up,ha.1,ha.2.2.2.2.1⟩,
      ⟨a.middle, (mem_countWords_iff _ _ _ _ _).mpr ⟨rfl,ha.2.2.2.2.2.1,ha.2.2.1⟩⟩,
      ⟨a.down,ha.2.1,ha.2.2.2.2.2.2.1⟩,
      ⟨a.tail, (mem_countWords_iff _ _ _ _ _).mpr ⟨rfl,ha.2.2.2.2.2.2.2,ha.2.2.2.1⟩⟩⟩
  let g : ExcursionProduct s t n →
      {a : ExcursionPieces k // a.Valid s t ∧ upCount a.middle + upCount a.tail = n} :=
    fun ⟨ab,p,q,v,l,m,d,r⟩ => by
      obtain ⟨hm,hmp,hmh⟩ := (mem_countWords_iff _ _ _ _ _).mp m.property
      obtain ⟨hr,hrp,hrh⟩ := (mem_countWords_iff _ _ _ _ _).mp r.property
      exact ⟨⟨l,m,d,r,p,q,v⟩,⟨l.property.1,d.property.1,hmh,hrh,
        l.property.2,hmp,d.property.2,hrp⟩,by rw [hm,hr]; exact ab.property⟩
  refine ⟨f,g,?_,?_⟩
  · intro a
    apply Subtype.ext
    cases a with | mk a ha => cases a; rfl
  · rintro ⟨⟨⟨a,b⟩,hab⟩,p,q,v,l,⟨m,hm0⟩,d,⟨r,hr0⟩⟩
    obtain ⟨hm,_,_⟩ := (mem_countWords_iff _ _ _ _ _).mp hm0
    obtain ⟨hr,_,_⟩ := (mem_countWords_iff _ _ _ _ _).mp hr0
    change upCount m = a at hm
    change upCount r = b at hr
    subst a
    subst b
    rfl

noncomputable instance transitionChoiceFintype {k : ℕ} (up : Bool) (s t : PopState k) :
    Fintype (TransitionChoice up s t) := by
  classical
  exact Fintype.ofFinset (Finset.univ.filter (fun l : PopLetter => isUp l = up ∧ popStep s l = some t))
    (fun l => by
      exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩)

theorem transitionChoice_card {k : ℕ} (up : Bool) (s t : PopState k) :
    (Fintype.card (TransitionChoice up s t) : ℚ) = transitionMatrix k up s t := by
  classical
  unfold transitionMatrix
  exact_mod_cast Fintype.card_of_subtype (Finset.univ.filter (fun l : PopLetter =>
    isUp l = up ∧ popStep s l = some t)) (fun l => by simp)

end KiwiLean.Wave13_4

open Finset Matrix
open scoped PowerSeries
namespace KiwiLean.Wave13_4

abbrev DegreeSplit (n : ℕ) := {ab : ℕ × ℕ // ab.1 + ab.2 = n}
noncomputable instance (n : ℕ) : Fintype (DegreeSplit n) :=
  Fintype.ofFinset (antidiagonal n) (fun _ => Finset.HasAntidiagonal.mem_antidiagonal)

noncomputable def splitEquiv (n : ℕ) : DegreeSplit n ≃ ↥(antidiagonal n) :=
  Equiv.subtypeEquivRight (fun _ => Finset.HasAntidiagonal.mem_antidiagonal.symm)

noncomputable abbrev ECount {k : ℕ} (a : ℕ) (s t : PopState k) : ℚ := (countWords true a s t).card

set_option maxHeartbeats 1500000 in
theorem excursion_count {k : ℕ} (s t : PopState k) (n : ℕ) :
    ECount (n+1) s t =
      ∑ ab ∈ antidiagonal n, ∑ p : PopState k, ∑ q : PopState k, ∑ v : PopState k,
        transitionMatrix k true s p * ECount ab.1 p q *
          transitionMatrix k false q v * ECount ab.2 v t := by
  classical
  let e := (excursionDegreeEquiv s t n).symm.trans (excursionProductEquiv s t n)
  have hc := Fintype.card_congr e
  change Fintype.card ↥(countWords true (n+1) s t) = Fintype.card (ExcursionProduct s t n) at hc
  rw [Fintype.card_coe] at hc
  have H := congrArg (fun a : ℕ => (a : ℚ)) hc
  simp only [ExcursionProduct, Fintype.card_sigma, Fintype.card_prod, Fintype.card_coe,
    Nat.cast_sum, Nat.cast_mul, transitionChoice_card, ← mul_assoc] at H
  unfold ECount
  rw [H]
  conv_rhs => rw [← Finset.sum_coe_sort]
  apply Fintype.sum_equiv (splitEquiv n)
  intro x
  rfl

end KiwiLean.Wave13_4

open Finset Matrix
open scoped PowerSeries
namespace KiwiLean.Wave13_4

abbrev OpenPrefixPieces {k : ℕ} (s t : PopState k) (n : ℕ) :=
  {a : PrefixPieces k // (∃ h, a.Valid s t h) ∧ upCount a.middle + upCount a.tail = n}

abbrev OpenPrefixWord {k : ℕ} (s t : PopState k) (n : ℕ) :=
  {w : List PopLetter // w ∈ countWords false (n+1) s t ∧ walkHeight 0 w ≠ some 0}

noncomputable def prefixDegreeEquiv {k : ℕ} (s t : PopState k) (n : ℕ) :
    OpenPrefixPieces s t n ≃ OpenPrefixWord s t n :=
  Equiv.ofBijective
    (fun a => ⟨a.val.word, by
      obtain ⟨h,hh⟩ := a.property.1
      have ⟨he,hr⟩ := a.val.valid_word hh
      have hd := a.val.up_degree hh
      have hn := a.property.2
      refine ⟨(mem_countWords_iff false (n+1) s t _).mpr ⟨by omega, hr, by simp [he]⟩, ?_⟩
      simp [he]⟩)
    ⟨fun a b hab => by
      obtain ⟨h,hh⟩ := a.property.1
      obtain ⟨j,hj⟩ := b.property.1
      have hw : a.val.word = b.val.word := congrArg Subtype.val hab
      have he := (a.val.valid_word hh).1
      have hf := (b.val.valid_word hj).1
      rw [hw,hf] at he
      have hEq : j = h := Nat.succ.inj (Option.some.inj he)
      subst j
      exact Subtype.ext (PrefixPieces.word_injective hh hj hw),
    fun w => by
      obtain ⟨hn,hr,hf⟩ := (mem_countWords_iff false (n+1) s t _).mp w.property.1
      have he : ∃ h, walkHeight 0 w.val = some (h+1) := by
        cases hh : walkHeight 0 w.val with
        | none =>
          change (walkHeight 0 w.val).isSome = true at hf
          simp [hh] at hf
        | some h =>
          cases h with
          | zero => exact (w.property.2 hh).elim
          | succ h => exact ⟨h,rfl⟩
      obtain ⟨h,hh⟩ := he
      obtain ⟨a,ha,he⟩ := PrefixPieces.of_word_exists hh hr
      have hd := a.up_degree ha
      rw [he,hn] at hd
      exact ⟨⟨a,⟨h,ha⟩,by omega⟩,Subtype.ext he⟩⟩

abbrev PrefixProduct {k : ℕ} (s t : PopState k) (n : ℕ) :=
  Σ ab : DegreeSplit n, Σ p : PopState k, Σ q : PopState k,
    {w : List PopLetter // w ∈ countWords true ab.val.1 s p} ×
      TransitionChoice true p q ×
      {w : List PopLetter // w ∈ countWords false ab.val.2 q t}

set_option maxHeartbeats 1500000 in
noncomputable def prefixProductEquiv {k : ℕ} (s t : PopState k) (n : ℕ) :
    OpenPrefixPieces s t n ≃ PrefixProduct s t n := by
  let f : OpenPrefixPieces s t n → PrefixProduct s t n := fun ⟨a,ha,hn⟩ => by
    have h := Classical.choose_spec ha
    exact ⟨⟨(upCount a.middle, upCount a.tail), hn⟩,a.beforeUp,a.afterUp,
      ⟨a.middle,(mem_countWords_iff _ _ _ _ _).mpr ⟨rfl,h.2.2.2.1,h.2.1⟩⟩,
      ⟨a.up,h.1,h.2.2.2.2.1⟩,
      ⟨a.tail,(mem_countWords_iff _ _ _ _ _).mpr ⟨rfl,h.2.2.2.2.2,by simp [h.2.2.1]⟩⟩⟩
  let g : PrefixProduct s t n → OpenPrefixPieces s t n := fun ⟨ab,p,q,m,l,r⟩ => by
    obtain ⟨hm,hmp,hmh⟩ := (mem_countWords_iff _ _ _ _ _).mp m.property
    obtain ⟨hr,hrp,hrh⟩ := (mem_countWords_iff _ _ _ _ _).mp r.property
    have H : ∃ e, walkHeight 0 r.val = some e := by
      change (walkHeight 0 r.val).isSome = true at hrh
      cases h : walkHeight 0 r.val with
      | none => simp [h] at hrh
      | some a => exact ⟨a,rfl⟩
    let e := Classical.choose H
    have he := Classical.choose_spec H
    exact ⟨⟨m,l,r,p,q⟩,⟨e,l.property.1,hmh,he,hmp,l.property.2,hrp⟩,
      by rw [hm,hr]; exact ab.property⟩
  refine ⟨f,g,?_,?_⟩
  · intro a
    apply Subtype.ext
    cases a with | mk a ha => cases a; rfl
  · rintro ⟨⟨⟨a,b⟩,hab⟩,p,q,⟨m,hm0⟩,l,⟨r,hr0⟩⟩
    obtain ⟨hm,_,_⟩ := (mem_countWords_iff _ _ _ _ _).mp hm0
    obtain ⟨hr,_,_⟩ := (mem_countWords_iff _ _ _ _ _).mp hr0
    change upCount m = a at hm
    change upCount r = b at hr
    subst a
    subst b
    rfl

end KiwiLean.Wave13_4

open Finset Matrix
open scoped PowerSeries
namespace KiwiLean.Wave13_4

noncomputable abbrev PCount {k : ℕ} (a : ℕ) (s t : PopState k) : ℚ := (countWords false a s t).card

noncomputable def prefixSumEquiv {k : ℕ} (s t : PopState k) (n : ℕ) :
    (↥(countWords true (n+1) s t) ⊕ OpenPrefixWord s t n) ≃
      ↥(countWords false (n+1) s t) := by
  classical
  let pr (w : ↥(countWords false (n+1) s t)) := walkHeight 0 w.val = some 0
  let e : ↥(countWords true (n+1) s t) ≃ {w // pr w} :=
    { toFun := fun ⟨w, hw⟩ => by
        obtain ⟨hn,hs,hh⟩ := (mem_countWords_iff true _ _ _ _).mp hw
        change walkHeight 0 w = some 0 at hh
        exact ⟨⟨w,(mem_countWords_iff false _ _ _ _).mpr ⟨hn,hs,by simp [hh]⟩⟩,hh⟩
      invFun := fun ⟨⟨w,hw⟩,hh⟩ => by
        obtain ⟨hn,hs,_⟩ := (mem_countWords_iff false _ _ _ _).mp hw
        exact ⟨w,(mem_countWords_iff true _ _ _ _).mpr ⟨hn,hs,hh⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let f : OpenPrefixWord s t n ≃ {w // ¬pr w} :=
    { toFun := fun ⟨w,h₁,h₂⟩ => ⟨⟨w,h₁⟩,h₂⟩
      invFun := fun ⟨⟨w,h₁⟩,h₂⟩ => ⟨w,h₁,h₂⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Equiv.sumCongr e f).trans (Equiv.sumCompl pr)

noncomputable instance {k : ℕ} (s t : PopState k) (n : ℕ) : Fintype (OpenPrefixWord s t n) := by
  classical
  exact Fintype.ofFinset ((countWords false (n+1) s t).filter fun w => walkHeight 0 w ≠ some 0)
    (fun _ => Finset.mem_filter)

set_option maxHeartbeats 1500000 in
theorem prefix_count {k : ℕ} (s t : PopState k) (n : ℕ) :
    PCount (n+1) s t =
      ECount (n+1) s t + ∑ ab ∈ antidiagonal n, ∑ p : PopState k, ∑ q : PopState k,
        ECount ab.1 s p * transitionMatrix k true p q * PCount ab.2 q t := by
  classical
  have hc := (Fintype.card_congr (prefixSumEquiv s t n)).symm
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe] at hc
  have hp := Fintype.card_congr ((prefixDegreeEquiv s t n).symm.trans (prefixProductEquiv s t n))
  rw [hp] at hc
  have H := congrArg (fun a : ℕ => (a : ℚ)) hc
  simp only [PrefixProduct, Fintype.card_sigma, Fintype.card_prod, Fintype.card_coe, Nat.cast_add,
    Nat.cast_sum, Nat.cast_mul, transitionChoice_card, ← mul_assoc] at H
  unfold PCount ECount
  rw [H]
  congr 1
  conv_rhs => rw [← Finset.sum_coe_sort]
  apply Fintype.sum_equiv (splitEquiv n)
  intro x
  rfl

end KiwiLean.Wave13_4

open Finset Matrix
open scoped PowerSeries
namespace KiwiLean.Wave13_4

theorem coeff_actualTransfer {k : ℕ} (e : Bool) (n : ℕ) (s t : PopState k) :
    PowerSeries.coeff n (actualTransfer e s t) = ((countWords e n s t).card : ℚ) := by
  exact PowerSeries.coeff_mk _ _

theorem coeff_four (n : ℕ) (u d : ℚ) (a b : ℚ⟦X⟧) :
    PowerSeries.coeff n (PowerSeries.C u * (a * (PowerSeries.C d * b))) =
      ∑ ab ∈ antidiagonal n, u * (PowerSeries.coeff ab.1 a *
        (d * PowerSeries.coeff ab.2 b)) := by
  rw [show PowerSeries.C u * (a * (PowerSeries.C d * b)) =
    PowerSeries.C (u*d) * (a*b) by rw [map_mul]; ring,
    PowerSeries.coeff_C_mul,PowerSeries.coeff_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem coeff_three (n : ℕ) (u : ℚ) (a b : ℚ⟦X⟧) :
    PowerSeries.coeff n (a * (PowerSeries.C u * b)) =
      ∑ ab ∈ antidiagonal n, PowerSeries.coeff ab.1 a *
        (u * PowerSeries.coeff ab.2 b) := by
  rw [mul_left_comm,PowerSeries.coeff_C_mul,PowerSeries.coeff_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem excursionTransfer_eq (k : ℕ) :
    let E := actualTransfer (k:=k) true
    let U := PowerSeries.C.mapMatrix (transitionMatrix k true)
    let D := PowerSeries.C.mapMatrix (transitionMatrix k false)
    E = 1 + (PowerSeries.X : ℚ⟦X⟧) • (U * E * D * E) := by
  classical
  intro E U D
  apply Matrix.ext
  intro s t
  apply PowerSeries.ext
  intro a
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add]
  cases a with
  | zero =>
    simp [E, coeff_actualTransfer, countWords_zero, Matrix.one_apply, PowerSeries.coeff_zero_X_mul]
  | succ n =>
    rw [show (1 : Matrix (PopState k) (PopState k) ℚ⟦X⟧) s t =
      PowerSeries.C (if s = t then 1 else 0) by simp [Matrix.one_apply]]
    rw [PowerSeries.coeff_succ_C, zero_add, PowerSeries.coeff_succ_X_mul]
    rw [show E s t = actualTransfer true s t from rfl, coeff_actualTransfer]
    change ECount (n+1) s t = _
    rw [excursion_count]
    rw [Matrix.mul_assoc,Matrix.mul_assoc]
    simp only [Matrix.mul_apply, Finset.mul_sum, map_sum, U, D,
      RingHom.mapMatrix_apply, Matrix.map_apply, coeff_four, E, coeff_actualTransfer]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro q _
    rw [Finset.sum_comm]
    simp only [ECount,mul_assoc]

theorem prefixTransfer_eq (k : ℕ) :
    let E := actualTransfer (k:=k) true
    let P := actualTransfer (k:=k) false
    let U := PowerSeries.C.mapMatrix (transitionMatrix k true)
    P = E + (PowerSeries.X : ℚ⟦X⟧) • (E * U * P) := by
  classical
  intro E P U
  apply Matrix.ext
  intro s t
  apply PowerSeries.ext
  intro a
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add]
  cases a with
  | zero => simp [E,P,coeff_actualTransfer,countWords_zero,PowerSeries.coeff_zero_X_mul]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul]
    simp only [E,P,coeff_actualTransfer]
    change PCount (n+1) s t = ECount (n+1) s t + _
    rw [prefix_count]
    congr 1
    rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply, Finset.mul_sum, map_sum, U,
      RingHom.mapMatrix_apply, Matrix.map_apply, coeff_three, coeff_actualTransfer]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.sum_comm]
    simp only [ECount,PCount,mul_assoc]

end KiwiLean.Wave13_4

open Finset Matrix
open scoped PowerSeries RatFunc LaurentSeries
namespace KiwiLean.Wave13_4
open PopState

noncomputable def acceptedWords (k n : ℕ) : Finset (List PopLetter) := by
  classical
  exact
  (groundWords n).filter fun w => upCount w = n ∧ AcceptedPopWalk k w

theorem mem_acceptedWords_iff (k n : ℕ) (w : List PopLetter) :
    w ∈ acceptedWords k n ↔ upCount w = n ∧ AcceptedPopWalk k w := by
  classical
  rw [acceptedWords,Finset.mem_filter,mem_groundWords,and_iff_right_of_imp]
  rintro ⟨hn,hh,_⟩
  cases h : walkHeight 0 w with
  | none => simp [h] at hh
  | some e => have he := walk_length_identity w h; omega

noncomputable def acceptedStates (k : ℕ) : Finset (PopState k) :=
  (Finset.univ : Finset (PopState k)).filter (fun j => accepts j = true)

theorem acceptedWords_biUnion (k n : ℕ) :
    acceptedWords k n = (acceptedStates k).biUnion (fun j => countWords false n initial j) := by
  ext w
  rw [mem_acceptedWords_iff, Finset.mem_biUnion]
  constructor
  · rintro ⟨hn,hh,hl⟩
    cases h : popRun (initial : PopState k) w with
    | none => simp [h] at hl
    | some j =>
      refine ⟨j,by simpa [acceptedStates,h] using hl,?_⟩
      exact (mem_countWords_iff false _ _ _ _).mpr ⟨hn,h,hh⟩
  · rintro ⟨j,hj,hw⟩
    obtain ⟨hn,hr,hh⟩ := (mem_countWords_iff false n (initial : PopState k) j w).mp hw
    exact ⟨hn,hh,by simpa [hr,acceptedStates] using hj⟩

theorem acceptedWords_card (k n : ℕ) :
    (acceptedWords k n).card = ∑ j ∈ acceptedStates k, (countWords false n initial j).card := by
  rw [acceptedWords_biUnion,Finset.card_biUnion]
  intro j _ j' _ hne
  refine Finset.disjoint_left.mpr ?_
  intro w h₁ h₂
  have ha := ((mem_countWords_iff false n (initial : PopState k) j w).mp h₁).2.1
  have hb := ((mem_countWords_iff false n (initial : PopState k) j' w).mp h₂).2.1
  exact hne (Option.some.inj (ha.symm.trans hb))

noncomputable def actualAcceptedSeries (k : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk (fun n => ((acceptedWords k n).card : ℚ))

theorem actualAcceptedSeries_eq (k : ℕ) : actualAcceptedSeries k =
    ∑ j ∈ acceptedStates k, actualTransfer false (initial : PopState k) j := by
  apply PowerSeries.ext
  intro n
  rw [actualAcceptedSeries, PowerSeries.coeff_mk, map_sum, acceptedWords_card, Nat.cast_sum]
  simp only [coeff_actualTransfer]

theorem actualAcceptedSeries_algebraic (k : ℕ) :
    IsAlgebraic (RatFunc ℚ) (algebraMap ℚ⟦X⟧ ℚ⸨X⸩ (actualAcceptedSeries k)) := by
  rw [actualAcceptedSeries_eq]
  exact accepted_transfer_series_algebraic _ _ _ _ (excursionTransfer_eq k)
    (prefixTransfer_eq k) _ _

end KiwiLean.Wave13_4
