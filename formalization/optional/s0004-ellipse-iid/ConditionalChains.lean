import OrientedHull
import KiwiLean.S0004.OrderedSubset
import KiwiLean.S0004.ClusterAveraging

/-! Exact §1 for fixed ordered abscissae and fixed extreme heights. The
geometric event is not defined to be the sum of assignments: it is true
convex independence in ℝ² and is proved equal to that sum with actual
Lebesgue measure. No properties of Alexandrov–Fenchel are used. -/
namespace KiwiLean.S0004.IID
open MeasureTheory Set Function
open scoped ENNReal BigOperators
variable {m : ℕ}

def absc (m : ℕ) (x : ℕ→ℝ) (i : Fin (m+2)) := x i.val
lemma absc_strict {x : ℕ→ℝ} (hx : StrictMono x) : StrictMono (absc m x) :=
  fun _ _ h=>hx h

lemma site_cases (r : Fin (m+2)) :
    r=0 ∨ r=Fin.last (m+1) ∨ ∃ i : Fin m, r=midSite i := by
  by_cases h : r.val=0
  · exact Or.inl (Fin.ext h)
  by_cases k : r.val=m+1
  · exact Or.inr (Or.inl (Fin.ext k))
  · exact Or.inr (Or.inr ⟨⟨r.val-1,by omega⟩,Fin.ext (by dsimp [midSite]; omega)⟩)

@[simp] lemma pad_neg (y : Fin m→ℝ) : pad (-y) = -pad y := by
  funext i; simp only [Pi.neg_apply,pad]; split <;> simp

noncomputable def pick (s : Finset (Fin m)) (y : Fin m→ℝ) : Fin s.card→ℝ :=
  fun j=>y (s.orderEmbOfFin rfl j)

private lemma pick_surj {s : Finset (Fin m)} {u : Fin m} (hu : u∈s) :
    ∃ k : Fin s.card, s.orderEmbOfFin rfl k=u := by
  change u∈range (s.orderEmbOfFin rfl)
  rwa [Finset.range_orderEmbOfFin]

noncomputable def embedKnot (s : Finset (Fin m)) (r : Fin (s.card+2)) : Fin (m+2) :=
  ⟨selectedIndex s r.val,by
    have H := (selectedIndex_strictMono s).monotone (show r.val≤s.card+1 by omega)
    rw [selectedIndex_last] at H; omega⟩

lemma embedKnot_mono (s : Finset (Fin m)) : StrictMono (embedKnot s) :=
  fun _ _ h=>(selectedIndex_strictMono s) h
@[simp] lemma embedKnot_zero (s : Finset (Fin m)) : embedKnot s 0=0 := Fin.ext rfl
@[simp] lemma embedKnot_last (s : Finset (Fin m)) :
    embedKnot s (Fin.last (s.card+1))=Fin.last (m+1) := Fin.ext (selectedIndex_last s)
@[simp] lemma embedKnot_mid (s : Finset (Fin m)) (i : Fin s.card) :
    embedKnot s (midSite i)=midSite (s.orderEmbOfFin rfl i) := Fin.ext (selectedIndex_interior s i)

lemma pad_pick (s : Finset (Fin m)) (y : Fin m→ℝ) (r : Fin (s.card+2)) :
    pad (pick s y) r = pad y (embedKnot s r) := by
  rcases site_cases r with rfl | rfl | ⟨i,rfl⟩ <;> simp [pick]

private lemma pos_forces_upper (x : ℕ→ℝ) (hx : StrictMono x) (y : Fin m→ℝ)
    (side : ∀j, UpperAt (absc m x) (pad y) j ∨ UpperAt (absc m x) (-pad y) j)
    (u : Fin m) (hu : 0 < y u) : UpperAt (absc m x) (pad y) (midSite u) := by
  rcases side (midSite u) with H|H
  · exact H
  · have hh := H 0 (Fin.last (m+1)) (show (0:Fin (m+2)) < midSite u by change 0 < u.val+1; omega)
      (show midSite u < Fin.last (m+1) by change u.val+1 < m+1; omega)
    rw [turn_neg] at hh
    simp only [turn,pad_last,pad_first,pad_mid,mul_zero,sub_zero] at hh
    change 0 < -((x (m+1)-x 0)*y u) at hh
    exact (not_lt_of_ge (neg_nonpos.mpr (mul_pos (sub_pos.mpr (hx (by omega))) hu).le) hh).elim

private lemma selected_from_sides (x : ℕ→ℝ) (hx : StrictMono x) (y U : Fin m→ℝ)
    (side : ∀j, UpperAt (absc m x) (pad y) j ∨ UpperAt (absc m x) (-pad y) j)
    (s : Finset (Fin m)) (h : ∀u∈s, 0 < y u ∧ y u≤U u) :
    pick s y ∈ selectedChain x U s := by
  refine ⟨fun i=>⟨(h _ (s.orderEmbOfFin_mem rfl i)).1.le,(h _ (s.orderEmbOfFin_mem rfl i)).2⟩,?_⟩
  intro i
  let l : Fin (s.card+2) := ⟨i.val,by omega⟩
  let r : Fin (s.card+2) := ⟨i.val+2,by omega⟩
  have H := pos_forces_upper x hx y side (s.orderEmbOfFin rfl i) (h _ (s.orderEmbOfFin_mem rfl i)).1
  have HL : embedKnot s l < midSite (s.orderEmbOfFin rfl i) := by
    rw [← embedKnot_mid]; apply embedKnot_mono; change i.val < i.val+1; omega
  have HR : midSite (s.orderEmbOfFin rfl i) < embedKnot s r := by
    rw [← embedKnot_mid]; apply embedKnot_mono; change i.val+1 < i.val+2; omega
  have T := H _ _ HL HR
  have p : pad (pick s y) l = prevHeight (pick s y) i := by
    dsimp [l,pad,prevHeight]; by_cases hi : 0 < i.val <;> simp [hi,i.isLt.le]
  have q : pad (pick s y) r = nextHeight (pick s y) i := by
    dsimp [r,pad,nextHeight]
    by_cases h' : i.val+1 < s.card
    · simp [h',show i.val+2 < s.card+1 by omega]
    · simp [h',show ¬i.val+2 < s.card+1 by omega]
  rw [← embedKnot_mid s i] at T
  simp only [turn,← pad_pick,p,q,pad_mid] at T
  change (x (selectedIndex s (i.val+2))-x (selectedIndex s (i.val+1)))*prevHeight (pick s y) i+
    (x (selectedIndex s (i.val+1))-x (selectedIndex s i.val))*nextHeight (pick s y) i ≤
    (x (selectedIndex s (i.val+2))-x (selectedIndex s i.val))*(pick s y i)
  change 0 < (x (selectedIndex s (i.val+2))-x (selectedIndex s i.val))*(pick s y i)-
    (x (selectedIndex s (i.val+2))-x (selectedIndex s (i.val+1)))*prevHeight (pick s y) i-
    (x (selectedIndex s (i.val+1))-x (selectedIndex s i.val))*nextHeight (pick s y) i at T
  linarith

/-- All samples are below a single globally concave graph passing through
precisely the prescribed upper sample knots and the two ends. -/
private lemma majorant (x : ℕ→ℝ) (hx : StrictMono x) (y U : Fin m→ℝ) (s : Finset (Fin m))
    (chain : pick s y∈selectedChain x U s) (hother : ∀i∉s, y i≤0) :
    ∃ f : ℝ→ℝ, AboveChords f ∧ (∀ r, pad y r ≤ f (absc m x r)) ∧
      ∀ i∈s, f (absc m x (midSite i))=y i := by
  obtain ⟨f,hf,ha,hb,hs⟩ := exists_aboveChords_extension (x ∘ selectedIndex s)
    (hx.comp (selectedIndex_strictMono s)) (pick s y) (fun i=>(chain.1 i).1) chain.2
  have fa : f (x 0)=0 := ha
  have fb : f (x (m+1))=0 := by simpa [Function.comp_def] using hb
  have sites (i : Fin m) (hi : i∈s) : f (x (i.val+1))=y i := by
    obtain ⟨k,rfl⟩ := pick_surj hi
    simpa [Function.comp_def,pick] using hs k
  refine ⟨f,hf,?_,sites⟩
  intro r
  rcases site_cases r with rfl | rfl | ⟨u,rfl⟩
  · simpa [absc] using fa.ge
  · simpa [absc] using fb.ge
  · rw [pad_mid]; change y u≤f (x (u.val+1))
    by_cases h : u∈s
    · exact (sites u h).ge
    · exact (hother u h).trans (hf.interior_nonneg (hx (by omega)) (hx (by omega)) fa fb)

private lemma upper_of_chain (x : ℕ→ℝ) (hx : StrictMono x) (y U : Fin m→ℝ)
    (s : Finset (Fin m)) (chain : pick s y∈selectedChain x U s) (hother : ∀i∉s, y i≤0)
    (hg : NoThree (absc m x) (pad y)) (u : Fin m) (hu : u∈s) :
    UpperAt (absc m x) (pad y) (midSite u) := by
  obtain ⟨f,hf,maj,sites⟩ := majorant x hx y U s chain hother
  intro i k hi hk
  let a := absc m x i
  let t := absc m x (midSite u)
  let b := absc m x k
  have A : a < t := absc_strict hx hi
  have B : t < b := absc_strict hx hk
  have h1 := mul_le_mul_of_nonneg_left (maj i) (sub_pos.mpr B).le
  have h2 := mul_le_mul_of_nonneg_left (maj k) (sub_pos.mpr A).le
  have h3 := hf A B; change (b-t)*f a+(t-a)*f b≤(b-a)*f t at h3
  have h4 : f t=y u := sites u hu
  have weak : 0≤turn (absc m x) (pad y) i (midSite u) k := by
    unfold turn; rw [pad_mid]
    change 0≤(b-a)*y u-(b-t)*pad y i-(t-a)*pad y k
    rw [h4] at h3; linarith
  exact lt_of_le_of_ne weak (hg i _ k hi hk).symm

def heightBox (U V y : Fin m→ℝ) : Prop := ∀ i, -V i≤y i ∧ y i≤U i
noncomputable def cell (x : ℕ→ℝ) (U V : Fin m→ℝ) (s : Finset (Fin m)) : Set (Fin m→ℝ) :=
  {y | pick s y∈selectedChain x U s ∧ pick sᶜ (-y)∈selectedChain x V sᶜ}

noncomputable def flattenedEvent (x : ℕ→ℝ) (U V : Fin m→ℝ) : Set (Fin m→ℝ) :=
  {y | heightBox U V y ∧ ConvexIndependent ℝ (fun i : Fin (m+2) => (absc m x i,pad y i))}

lemma cell_sign {x : ℕ→ℝ} {y U V : Fin m→ℝ} {s : Finset (Fin m)}
    (h : y∈cell x U V s) (i : Fin m) :
    (i∈s → 0≤y i ∧ y i≤U i) ∧ (i∉s → y i≤0 ∧ -V i≤y i) := by
  constructor
  · intro hm; obtain ⟨j,rfl⟩ := pick_surj hm; exact h.1.1 j
  · intro hm; obtain ⟨j,rfl⟩ := pick_surj (Finset.mem_compl.mpr hm)
    have H := h.2.1 j
    change 0≤ -(y _) ∧ -(y _)≤V _ at H; constructor <;> linarith [H.1,H.2]

/-- At fixed endpoints this is the exact conditional upper/lower chain
classification for the true convex hull, outside explicitly null collinearities. -/
theorem flattenedEvent_iff_cell (x : ℕ→ℝ) (hx : StrictMono x) (U V y : Fin m→ℝ)
    (hU : ∀ i,0≤U i) (hV : ∀i,0≤V i) (hg : NoThree (absc m x) (pad y)) :
    y∈flattenedEvent x U V ↔ ∃ s : Finset (Fin m), y∈cell x U V s := by
  classical
  have hg' : NoThree (absc m x) (pad (-y)) := by
    intro i j k hi hk; simpa [pad_neg,turn_neg] using hg i j k hi hk
  constructor
  · rintro ⟨box,conv⟩
    have two := (convexIndependent_iff_sides _ _ (absc_strict hx) hg).mp conv
    have two' : ∀j, UpperAt (absc m x) (pad (-y)) j ∨ UpperAt (absc m x) (-pad (-y)) j := by
      intro j; simpa [pad_neg] using (two j).symm
    let s := Finset.univ.filter (fun i => 0 < y i)
    refine ⟨s,selected_from_sides x hx y U two s (fun i hi=>⟨(Finset.mem_filter.mp hi).2,(box i).2⟩),
      selected_from_sides x hx (-y) V two' sᶜ ?_⟩
    intro i hi
    have H : ¬0 < y i := by simpa [s] using hi
    have hne : y i≠0 := by
      intro he
      have hh := hg 0 (midSite i) (Fin.last (m+1))
        (show (0:Fin (m+2)) < midSite i by change 0 < i.val+1; omega)
        (show midSite i < Fin.last (m+1) by change i.val+1 < m+1; omega)
      simp [turn,he] at hh
    exact ⟨neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt H) hne),by change -y i≤V i; linarith [(box i).1]⟩
  · rintro ⟨s,hs⟩
    refine ⟨?_,(convexIndependent_iff_sides _ _ (absc_strict hx) hg).mpr ?_⟩
    · intro i
      by_cases h : i∈s
      · obtain ⟨a,b⟩ := (cell_sign hs i).1 h; exact ⟨(neg_nonpos.mpr (hV i)).trans a,b⟩
      · obtain ⟨a,b⟩ := (cell_sign hs i).2 h; exact ⟨b,a.trans (hU i)⟩
    · intro j
      rcases site_cases j with rfl | rfl | ⟨u,rfl⟩
      · exact Or.inl fun i k hi _ => (Fin.not_lt_zero i hi).elim
      · exact Or.inl fun i k _ hk => (not_lt_of_ge (Fin.le_last k) hk).elim
      · by_cases h : u∈s
        · exact Or.inl (upper_of_chain x hx y U s hs.1 (fun i hi=>((cell_sign hs i).2 hi).1) hg u h)
        · right; rw [← pad_neg]
          exact upper_of_chain x hx (-y) V sᶜ hs.2 (fun i hi=>neg_nonpos.mpr
            ((cell_sign hs i).1 (by simpa using hi)).1) hg' u (Finset.mem_compl.mpr h)

#print axioms flattenedEvent_iff_cell
end KiwiLean.S0004.IID
