import KiwiLean.Wave13_4.LayerCodes

/-! The finite block codes encode canonical layers and preserve the inversion bounds. -/

namespace KiwiLean.Wave13_4

def LayerLowerBound (lo : ℕ) (L : List (List ℕ)) : Prop :=
  ∀ a ∈ L, ∀ x ∈ a, lo ≤ x

theorem canonical_cons {k : ℕ} {a : List ℕ} {L : List (List ℕ)}
    (ha : GoodLayer k a) (hL : CanonicalPopLayering k L)
    (hb : ∀ b r, L = b :: r → OrderedBoundary a b ∧ AscentBoundary a b) :
    CanonicalPopLayering k (a :: L) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro b h
    rcases List.mem_cons.mp h with rfl | h
    · exact ha
    · exact hL.1.1 b h
  · cases L with
    | nil => simp
    | cons b r => exact List.isChain_cons_cons.mpr ⟨(hb b r rfl).1,hL.1.2⟩
  · cases L with
    | nil => simp
    | cons b r => exact List.isChain_cons_cons.mpr ⟨(hb b r rfl).2,hL.2⟩

theorem constant_goodLayer {k n x : ℕ} (hk : 0 < k) (hn : n ≠ 0) :
    GoodLayer k (List.replicate n x) := by
  refine ⟨?_,List.pairwise_replicate_of_refl,?_⟩
  · simpa using hn
  · simp [List.toFinset_replicate_of_ne_zero hn]; omega

theorem constant_layer_bounds {n x y : ℕ} (h : y ∈ List.replicate n x) : y = x :=
  (List.mem_replicate.mp h).2

theorem principal_repeat_boundary {k : ℕ} {b : PopBlock} (h : b.Valid k) (lo : ℕ)
    (hr : b.repeats ≠ 0) :
    OrderedBoundary (b.principal lo) (List.replicate b.repeats (b.peak lo)) ∧
      AscentBoundary (b.principal lo) (List.replicate b.repeats (b.peak lo)) := by
  refine ⟨?_,b.repeat_ascent h lo hr⟩
  intro x hx y hy
  rw [constant_layer_bounds hy]
  exact (b.principal_bounds lo hx).2

theorem boundary_of_ordered_peaks {a b : List ℕ} {x y : ℕ} (ha : a ≠ [])
    (hb : b.head? = some y) (h1 : ∀ z ∈ a, z ≤ x) (h2 : ∀ z ∈ b, x ≤ z) (hxy : x < y) :
    OrderedBoundary a b ∧ AscentBoundary a b := by
  let z := a.getLast ha
  have hz : a.getLast? = some z := List.getLast?_eq_some_getLast ha
  exact ⟨fun u hu v hv => (h1 u hu).trans (h2 v hv),
    ⟨z,y,hz,hb,lt_of_le_of_lt (h1 z (option_last_mem hz)) hxy⟩⟩

theorem layersOfBlocks_head (lo : ℕ) (b : PopBlock) (bs : List PopBlock) :
    (layersOfBlocks lo (b::bs)).head? = some (b.principal lo) := rfl

theorem layersOfBlocks_bounds {k : ℕ} (lo : ℕ) (bs : List PopBlock)
    (h : ∀ b ∈ bs, b.Valid k) : LayerLowerBound lo (layersOfBlocks lo bs) := by
  induction bs generalizing lo with
  | nil => simp [layersOfBlocks,LayerLowerBound]
  | cons b bs ih =>
    have hb := h b (by simp)
    have ht := ih (b.peak lo) (fun u hu => h u (List.mem_cons_of_mem _ hu))
    intro a ha y hy
    simp only [layersOfBlocks,List.mem_append] at ha
    rcases ha with ha | ha
    · simp only [PopBlock.layers,List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact (b.principal_bounds lo hy).1
      · by_cases hr : b.repeats = 0
        · simp [hr] at ha
        · simp [hr] at ha
          subst a
          rw [constant_layer_bounds hy]
          exact (b.peak_strict hb lo).le
    · exact (b.peak_strict hb lo).le.trans (ht a ha y hy)

theorem layersOfBlocks_canonical {k : ℕ} (lo : ℕ) (bs : List PopBlock)
    (h : ∀ b ∈ bs, b.Valid k) : CanonicalPopLayering k (layersOfBlocks lo bs) := by
  induction bs generalizing lo with
  | nil => exact ⟨⟨by simp [layersOfBlocks],by simp [layersOfBlocks]⟩,by simp [layersOfBlocks]⟩
  | cons b bs ih =>
    have hb := h b (by simp)
    have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le _) hb.2.2.1
    let r := layersOfBlocks (b.peak lo) bs
    have hr : CanonicalPopLayering k r := ih _ (fun u hu => h u (List.mem_cons_of_mem _ hu))
    have hrb : LayerLowerBound (b.peak lo) r := layersOfBlocks_bounds _ _ (fun u hu =>
      h u (List.mem_cons_of_mem _ hu))
    have hR (a : List ℕ) (ha : a ≠ []) (hupper : ∀ z ∈ a, z ≤ b.peak lo)
        (c : List ℕ) (t : List (List ℕ)) (he : r = c::t) :
        OrderedBoundary a c ∧ AscentBoundary a c := by
      cases bs with
      | nil => simp [r,layersOfBlocks] at he
      | cons d ds =>
        have hc : d.principal (b.peak lo) = c := by
          exact Option.some.inj ((layersOfBlocks_head (b.peak lo) d ds).symm.trans (congrArg List.head? he))
        apply boundary_of_ordered_peaks ha
          (hc ▸ d.principal_head (b.peak lo)) hupper
          (hrb c (he ▸ List.mem_cons_self ..))
        exact d.peak_strict (h d (by simp)) _
    change CanonicalPopLayering k (b.layers lo ++ r)
    by_cases hrep : b.repeats = 0
    · simp only [PopBlock.layers,hrep,ite_true,List.cons_append,List.nil_append]
      exact canonical_cons (b.principal_valid hb lo) hr
        (hR _ (b.principal_valid hb lo).1 (fun _ hz => (b.principal_bounds lo hz).2))
    · simp only [PopBlock.layers,ite_eq_right hrep,List.cons_append,List.nil_append]
      apply canonical_cons (b.principal_valid hb lo) ?_ (fun _ _ he => ?_)
      · have hv := constant_goodLayer (x:=b.peak lo) hk hrep
        exact canonical_cons hv hr (hR _ hv.1 (fun _ hz => (constant_layer_bounds hz).le))
      · obtain ⟨rfl,_⟩ := List.cons.inj he
        exact principal_repeat_boundary hb lo hrep

end KiwiLean.Wave13_4

namespace KiwiLean.Wave13_4

def LayerHeadAbove (lo : ℕ) (L : List (List ℕ)) : Prop :=
  ∀ a r x, L = a :: r → a.head? = some x → lo < x

theorem lower_after_head {k x : ℕ} {a : List ℕ} {L : List (List ℕ)}
    (h : CanonicalPopLayering k ((x::a)::L)) : LayerLowerBound x L := by
  intro b hb y hy
  exact (List.pairwise_cons.mp (pairwise_boundary_of_layers h.1)).1 b hb x (by simp) y hy

theorem above_after_constant {k x n : ℕ} {L : List (List ℕ)}
    (h : CanonicalPopLayering k (List.replicate n x :: L)) : LayerHeadAbove x L := by
  rintro a r y rfl hy
  obtain ⟨z,t,hz,ht,hzt⟩ := (List.isChain_cons_cons.mp h.2).1
  have he := Option.some.inj (hy.symm.trans ht)
  subst t
  have hx := constant_layer_bounds (option_last_mem hz)
  exact hx ▸ hzt

theorem layersToBlocks_exists {k : ℕ} (lo : ℕ) (L : List (List ℕ))
    (h : CanonicalPopLayering k L) (hl : LayerLowerBound lo L) (hh : LayerHeadAbove lo L) :
    ∃ bs, layersOfBlocks lo bs = L ∧ ∀ b ∈ bs, b.Valid k := by
  cases L with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons a L =>
    have ha := h.1.1 a (by simp)
    cases a with
    | nil => exact (ha.1 rfl).elim
    | cons x u =>
      have hx : lo < x := hh _ _ _ rfl rfl
      have hlu : ∀ z ∈ u, lo ≤ z :=
        fun z hz => hl (x :: u) (by simp) z (List.mem_cons_of_mem _ hz)
      have ht := canonical_tail h
      have hl' : LayerLowerBound x L := lower_after_head h
      have hB (r : ℕ) (hr : r ≠ 0 → dropValues x u ≠ []) :
          let b := encodePrincipal lo x u r
          b.Valid k ∧ b.peak lo = x ∧ b.principal lo = x::u := by
        intro b
        exact ⟨encodePrincipal_valid hx ha hlu hr,
          by simp [b,encodePrincipal,PopBlock.peak,maskFor_length,Nat.add_sub_of_le hx.le],
          encodePrincipal_roundtrip hx.le ha.2.1 hlu⟩
      cases L with
      | nil =>
        let b := encodePrincipal lo x u 0
        obtain ⟨hv,_,hp⟩ := hB 0 (by simp)
        refine ⟨[b],?_, by simp [b,hv]⟩
        change b.layers lo ++ [] = _
        rw [PopBlock.layers,show b.repeats = 0 from rfl,ite_eq_left rfl,List.append_nil]
        exact congrArg (fun x => [x]) hp
      | cons c L =>
        have hc := ht.1.1 c (by simp)
        cases c with
        | nil => exact (hc.1 rfl).elim
        | cons y v =>
          have hxy : x ≤ y := hl' (y::v) (by simp) y (by simp)
          by_cases hEq : x = y
          · subst y
            have hab := (List.isChain_cons_cons.mp h.1.2).1
            have hAsc := (List.isChain_cons_cons.mp h.2).1
            obtain ⟨hConst,hDrop⟩ := equal_peak_of_canonical ha hc hab hAsc
            let r := (x :: v).length
            have hLen : r ≠ 0 := by simp [r]
            have hRep : x :: v = List.replicate r x :=
              eq_replicate_of_const _ _ (by
                intro y hy
                rcases List.mem_cons.mp hy with rfl | hy
                · rfl
                · exact hConst y hy)
            have hL : LayerHeadAbove x L := by
              rw [hRep] at ht
              exact above_after_constant ht
            obtain ⟨bs,hbs,hV⟩ := layersToBlocks_exists x L (canonical_tail ht)
              (fun a ha => hl' a (List.mem_cons_of_mem _ ha)) hL
            let b := encodePrincipal lo x u r
            obtain ⟨hv,hp,hpr⟩ := hB r (fun _ => hDrop)
            refine ⟨b::bs,?_,?_⟩
            · change b.layers lo ++ layersOfBlocks (b.peak lo) bs = (x::u)::(x::v)::L
              change b.peak lo = x at hp
              change b.principal lo = _ at hpr
              unfold PopBlock.layers
              rw [show b.repeats = r from rfl,ite_eq_right hLen,hp,hpr,hbs,← hRep]
              rfl
            · intro c hc
              rcases List.mem_cons.mp hc with rfl | hc
              · exact hv
              · exact hV c hc
          · have hL : LayerHeadAbove x ((y::v)::L) := by
              intro a r z hh hz
              obtain ⟨rfl,_⟩ := List.cons.inj hh
              have he : y = z := Option.some.inj hz
              subst z
              omega
            obtain ⟨bs,hbs,hV⟩ := layersToBlocks_exists x ((y::v)::L) ht hl' hL
            let b := encodePrincipal lo x u 0
            obtain ⟨hv,hp,hpr⟩ := hB 0 (by simp)
            refine ⟨b::bs,?_,?_⟩
            · change b.layers lo ++ layersOfBlocks (b.peak lo) bs = (x::u)::(y::v)::L
              change b.peak lo = x at hp
              change b.principal lo = _ at hpr
              unfold PopBlock.layers
              rw [show b.repeats = 0 from rfl,ite_eq_left rfl,hp,hpr,hbs]
              rfl
            · intro c hc
              rcases List.mem_cons.mp hc with rfl | hc
              · exact hv
              · exact hV c hc
termination_by L.length
decreasing_by
  all_goals simp_all

end KiwiLean.Wave13_4

namespace KiwiLean.Wave13_4

def repeatSize (m : ℕ) : List (List ℕ) → ℕ
  | [] => 0
  | a :: _ => if a.head? = some m then a.length else 0

theorem layers_visibleRepeat {k : ℕ} (lo : ℕ) (b : PopBlock) (bs : List PopBlock)
    (hv : ∀ c ∈ bs, c.Valid k) :
    repeatSize (b.peak lo) (layersOfBlocks lo (b::bs)).tail = b.repeats := by
  by_cases hr : b.repeats = 0
  · have H : (layersOfBlocks lo (b::bs)).tail = layersOfBlocks (b.peak lo) bs := by
      simp [layersOfBlocks,PopBlock.layers,hr]
    rw [H,hr]
    cases bs with
    | nil => rfl
    | cons c cs =>
      have hc := (c.peak_strict (hv c (by simp)) (b.peak lo)).ne'
      unfold layersOfBlocks PopBlock.layers repeatSize
      simp [c.principal_head,hc]
  · have H : (layersOfBlocks lo (b::bs)).tail =
        List.replicate b.repeats (b.peak lo) :: layersOfBlocks (b.peak lo) bs := by
      simp [layersOfBlocks,PopBlock.layers,hr]
    rw [H]
    cases hh : b.repeats with
    | zero => contradiction
    | succ r => simp [repeatSize, List.replicate_succ]

theorem layerBlocks_injective {k : ℕ} (lo : ℕ) (bs cs : List PopBlock)
    (hb : ∀ b ∈ bs, b.Valid k) (hc : ∀ c ∈ cs, c.Valid k)
    (he : layersOfBlocks lo bs = layersOfBlocks lo cs) : bs = cs := by
  induction bs generalizing cs lo with
  | nil =>
    cases cs with
    | nil => rfl
    | cons c cs =>
      have he' := congrArg List.head? he
      simp [layersOfBlocks,PopBlock.layers] at he'
  | cons b bs ih =>
    cases cs with
    | nil =>
      have he' := congrArg List.head? he
      simp [layersOfBlocks,PopBlock.layers] at he'
    | cons c cs =>
      have hb₀ := hb b (by simp)
      have hc₀ := hc c (by simp)
      have hb' : ∀ b ∈ bs, b.Valid k := fun b h => hb b (List.mem_cons_of_mem _ h)
      have hc' : ∀ c ∈ cs, c.Valid k := fun c h => hc c (List.mem_cons_of_mem _ h)
      have H := congrArg List.head? he
      rw [layersOfBlocks_head,layersOfBlocks_head] at H
      have hp := Option.some.inj H
      have hPeak := congrArg List.head? hp
      rw [b.principal_head,c.principal_head] at hPeak
      have hPeak' := Option.some.inj hPeak
      have hR : b.repeats = c.repeats := by
        rw [← layers_visibleRepeat lo b bs hb', ← layers_visibleRepeat lo c cs hc',
          hPeak',he]
      obtain ⟨u,hu,hen⟩ := b.encode_decode hb₀ lo
      obtain ⟨v,hv,hen'⟩ := c.encode_decode hc₀ lo
      rw [hu,hv,hPeak'] at hp
      obtain ⟨_,rfl⟩ := List.cons.inj hp
      rw [hPeak',hR,hen'] at hen
      subst c
      have hh : layersOfBlocks (b.peak lo) bs = layersOfBlocks (b.peak lo) cs :=
        List.append_cancel_left he
      rw [ih _ _ hb' hc' hh]

end KiwiLean.Wave13_4

namespace KiwiLean.Wave13_4
open PopState

/-- At offset n the next value may be at most n (zero-based indexing). -/
def InversionFrom (n : ℕ) : List ℕ → Prop
  | [] => True
  | x :: w => x ≤ n ∧ InversionFrom (n+1) w

theorem inversionFrom_iff_index (n : ℕ) (w : List ℕ) :
    InversionFrom n w ↔ ∀ i : Fin w.length, w.get i ≤ n + i.val := by
  induction w generalizing n with
  | nil =>
    simp [InversionFrom]
  | cons x w ih =>
    rw [InversionFrom,ih]
    constructor
    · rintro ⟨hx,h⟩ i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hx
      · simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h j
    · intro h
      refine ⟨?_,fun j => ?_⟩
      · simpa using h ⟨0,by simp⟩
      · simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h j.succ

theorem inversionFrom_append (n : ℕ) (a b : List ℕ) :
    InversionFrom n (a++b) ↔ InversionFrom n a ∧ InversionFrom (n+a.length) b := by
  induction a generalizing n with
  | nil => simp [InversionFrom]
  | cons x xs ih =>
    simp [InversionFrom,ih,Nat.add_left_comm,Nat.add_comm,and_assoc]

theorem inversionFrom_bound (n : ℕ) (a : List ℕ) (h : ∀ x ∈ a, x ≤ n) :
    InversionFrom n a := by
  induction a generalizing n with
  | nil => trivial
  | cons x xs ih =>
    exact ⟨h x (by simp),ih (n+1) (fun y hy => (h y (List.mem_cons_of_mem _ hy)).trans (by omega))⟩

theorem PopBlock.flat_length (b : PopBlock) (lo : ℕ) : (b.layers lo).flatten.length = b.width := by
  by_cases hr : b.repeats = 0 <;> simp [PopBlock.layers,PopBlock.principal,PopBlock.width,expandLayer_length,hr] <;> omega

theorem PopBlock.flat_head (b : PopBlock) (lo : ℕ) :
    ∃ ys, (b.layers lo).flatten = b.peak lo :: ys := by
  obtain ⟨ys,hy⟩ := b.principal_shape lo
  exact ⟨ys ++ (if b.repeats = 0 then [] else [List.replicate b.repeats (b.peak lo)]).flatten,
    by simp [PopBlock.layers,hy]⟩

theorem PopBlock.flat_upper (b : PopBlock) (lo : ℕ) (x : ℕ) (h : x ∈ (b.layers lo).flatten) :
    x ≤ b.peak lo := by
  simp only [PopBlock.layers,List.flatten_cons,List.mem_append] at h
  rcases h with h | h
  · exact (b.principal_bounds lo h).2
  · by_cases hr : b.repeats = 0
    · simp [hr] at h
    · simp only [ite_eq_right hr,List.flatten_cons,List.flatten_nil,List.append_nil] at h
      exact (constant_layer_bounds h).le

theorem PopBlock.inversion_iff (b : PopBlock) (lo n : ℕ) :
    InversionFrom n (b.layers lo).flatten ↔ b.peak lo ≤ n := by
  refine ⟨?_, fun h => inversionFrom_bound _ _ (fun x hx => (b.flat_upper lo x hx).trans h)⟩
  intro h
  obtain ⟨ys,hy⟩ := b.flat_head lo
  rw [hy] at h
  exact h.1

theorem blocks_inversion_iff (bs : List PopBlock) (lo n : ℕ) (h : lo ≤ n) :
    InversionFrom n (layersOfBlocks lo bs).flatten ↔ (walkHeight (n-lo) (blocksWord bs)).isSome := by
  induction bs generalizing lo n with
  | nil => simp [InversionFrom,layersOfBlocks,blocksWord,walkHeight]
  | cons b bs ih =>
    simp only [layersOfBlocks,List.flatten_append,inversionFrom_append,
      b.inversion_iff,b.flat_length]
    have K : blocksWord (b::bs) = b.word ++ blocksWord bs := rfl
    rw [K,walkHeight_append,b.walk]
    by_cases hPeak : b.peak lo ≤ n
    · have hD : b.downs.length ≤ n-lo := by unfold PopBlock.peak at hPeak; omega
      simp only [hPeak,true_and,ite_eq_left hD,Option.bind_some]
      rw [ih _ _ (by omega)]
      have H : n + b.width - b.peak lo = n-lo-b.downs.length+b.width := by
        unfold PopBlock.peak at *
        omega
      rw [H]
    · have hD : ¬ b.downs.length ≤ n-lo := by unfold PopBlock.peak at hPeak; omega
      simp [hPeak,hD]

theorem blocks_word_run {k : ℕ} (bs : List PopBlock) (h : ∀ b ∈ bs, b.Valid k) (s : Fin 4) :
    AcceptFrom (.inl s : PopState k) (blocksWord bs) := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨t,ht⟩ := b.run (h b (by simp)) s
    have H := ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) t
    unfold AcceptFrom at H ⊢
    change ((popRun (.inl s : PopState k) (b.word ++ blocksWord bs)).any accepts = true)
    rwa [popRun_append,ht,Option.bind_some]

theorem zero_run_height (h n : ℕ) : walkHeight h (List.replicate n .u0) = some (h+n) := by
  induction n generalizing h with
  | zero => simp [walkHeight]
  | succ n ih => simp [List.replicate_succ,walkHeight,isUp,ih,Nat.add_assoc,Nat.add_left_comm]; omega

theorem zero_run_pop {k : ℕ} (n : ℕ) :
    popRun (initial : PopState k) (List.replicate n .u0) = some initial := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ,popRun,popStep,initial] using ih

def blocksEncoding (q : ℕ) (bs : List PopBlock) : List PopLetter :=
  List.replicate q .u0 ++ blocksWord bs

noncomputable def blocksInversion (q : ℕ) (bs : List PopBlock) : List ℕ :=
  List.replicate q 0 ++ (layersOfBlocks 0 bs).flatten

theorem blocks_inversion {q : ℕ} {bs : List PopBlock} :
    InversionFrom 0 (blocksInversion q bs) ↔ (walkHeight 0 (blocksEncoding q bs)).isSome := by
  rw [blocksInversion,inversionFrom_append,blocksEncoding,walkHeight_append,zero_run_height]
  simp only [List.length_replicate,zero_add,Option.bind_some]
  have h : InversionFrom 0 (List.replicate q 0) := inversionFrom_bound _ _
    (fun _ hz => (constant_layer_bounds hz).le)
  simp only [h,true_and]
  simpa using blocks_inversion_iff bs 0 q (Nat.zero_le q)

theorem blocks_accepts {k q : ℕ} {bs : List PopBlock} (h : ∀ b ∈ bs, b.Valid k) :
    AcceptFrom (initial : PopState k) (blocksEncoding q bs) := by
  unfold blocksEncoding AcceptFrom
  rw [popRun_append,zero_run_pop,Option.bind_some]
  exact blocks_word_run bs h 0

end KiwiLean.Wave13_4

namespace KiwiLean.Wave13_4

theorem blocksInversion_sortable {k q : ℕ} {bs : List PopBlock}
    (hk : 0 < k) (hv : ∀ b ∈ bs, b.Valid k) : PopSortable k (blocksInversion q bs) := by
  let L := layersOfBlocks 0 bs
  have H := layersOfBlocks_canonical 0 bs hv
  by_cases hq : q = 0
  · subst q
    exact pop_sortable_iff_layers.mpr ⟨L, rfl, H.1⟩
  · refine pop_sortable_iff_layers.mpr ⟨List.replicate q 0 :: L,rfl,?_⟩
    refine (canonical_cons (constant_goodLayer hk hq) H ?_).1
    intro a r ha
    cases bs with
    | nil => simp [layersOfBlocks] at ha
    | cons b bs =>
      have he : b.principal 0 = a := Option.some.inj
        ((layersOfBlocks_head 0 b bs).symm.trans (congrArg List.head? ha))
      exact boundary_of_ordered_peaks (constant_goodLayer hk hq).1 (he ▸ b.principal_head 0)
        (fun _ hx => (constant_layer_bounds hx).le) (fun _ _ => Nat.zero_le _)
        (b.peak_strict (hv b (by simp)) 0)

theorem blocksInversion_exists {k : ℕ} {w : List ℕ}
    (hS : PopSortable k w) (hI : InversionFrom 0 w) :
    ∃ q bs, blocksInversion q bs = w ∧ ∀ b ∈ bs, b.Valid k := by
  obtain ⟨L,⟨he,hL⟩,_⟩ := pop_sortable_iff_canonical.mp hS
  subst w
  cases L with
  | nil => exact ⟨0,[],rfl,by simp⟩
  | cons a L =>
    have ha := hL.1.1 a (by simp)
    cases a with
    | nil => exact (ha.1 rfl).elim
    | cons x u =>
      have hx : x = 0 := Nat.eq_zero_of_le_zero hI.1
      subst x
      have hR : 0 :: u = List.replicate (0::u).length 0 := by
        apply eq_replicate_of_const
        intro z hz
        exact Nat.eq_zero_of_le_zero (layer_head_max ha.2.1 rfl hz)
      have ht := canonical_tail hL
      have higher : LayerHeadAbove 0 L := by
        rw [hR] at hL
        exact above_after_constant hL
      obtain ⟨bs,hb,hV⟩ := layersToBlocks_exists 0 L ht (fun _ _ _ _ => Nat.zero_le _) higher
      refine ⟨(0::u).length,bs,?_,hV⟩
      rw [blocksInversion,hb,← hR]
      rfl

theorem blocks_grade (bs : List PopBlock) (lo : ℕ) :
    upCount (blocksWord bs) = (layersOfBlocks lo bs).flatten.length := by
  induction bs generalizing lo with
  | nil => rfl
  | cons b bs ih =>
    have h : blocksWord (b::bs) = b.word ++ blocksWord bs := rfl
    simp [h,upCount_append,b.degree,layersOfBlocks,List.flatten_append,b.flat_length,ih (b.peak lo)]

theorem blocksEncoding_grade (q : ℕ) (bs : List PopBlock) :
    upCount (blocksEncoding q bs) = (blocksInversion q bs).length := by
  have h := walk_length_identity _ (zero_run_height 0 q)
  simp only [List.length_replicate,Nat.zero_add, Nat.add_zero] at h
  have H : upCount (List.replicate q .u0) = q := by omega
  rw [blocksEncoding,upCount_append,H,blocks_grade bs 0,blocksInversion,
    List.length_append,List.length_replicate]

theorem blocksEncoding_inj {k q q' : ℕ} {bs cs : List PopBlock}
    (hb : ∀ b ∈ bs, b.Valid k) (hc : ∀ c ∈ cs, c.Valid k)
    (he : blocksEncoding q bs = blocksEncoding q' cs) : q = q' ∧ bs = cs := by
  have H (w : List PopLetter) (h : DownBoundary w) :
      ∀ a xs, w = a :: xs → (a == .u0) = false := by
    rintro a xs rfl
    cases a <;> first | rfl | exact False.elim h
  have h₁ := take_drop_cut (· == .u0) (List.replicate q .u0) (blocksWord bs)
    (by intro x hx; obtain ⟨_,rfl⟩ := List.mem_replicate.mp hx; rfl)
    (H _ (blocksWord_boundary bs hb))
  have h₂ := take_drop_cut (· == .u0) (List.replicate q' .u0) (blocksWord cs)
    (by intro x hx; obtain ⟨_,rfl⟩ := List.mem_replicate.mp hx; rfl)
    (H _ (blocksWord_boundary cs hc))
  change List.replicate q .u0 ++ blocksWord bs = List.replicate q' .u0 ++ blocksWord cs at he
  rw [he] at h₁
  exact ⟨by simpa using congrArg List.length (h₁.1.symm.trans h₂.1),
    blocksWord_injective bs cs hb hc (h₁.2.symm.trans h₂.2)⟩

theorem blocksInversion_inj {k q q' : ℕ} {bs cs : List PopBlock}
    (hb : ∀ b ∈ bs, b.Valid k) (hc : ∀ c ∈ cs, c.Valid k)
    (he : blocksInversion q bs = blocksInversion q' cs) : q = q' ∧ bs = cs := by
  have HH (bs : List PopBlock) (h : ∀ b ∈ bs, b.Valid k) :
      ∀ a xs, (layersOfBlocks 0 bs).flatten = a :: xs → decide (a = 0) = false := by
    intro a xs hEq
    cases bs with
    | nil => simp [layersOfBlocks] at hEq
    | cons b bs =>
      have ht : (layersOfBlocks 0 (b::bs)).flatten.head? = some (b.peak 0) := by
        obtain ⟨ys,hy⟩ := b.flat_head 0
        rw [layersOfBlocks,List.flatten_append,hy]
        rfl
      rw [hEq] at ht
      have hZ : a = b.peak 0 := Option.some.inj ht
      exact decide_eq_false (hZ ▸ (b.peak_strict (h b (by simp)) 0).ne')
  have hf (q : ℕ) (bs : List PopBlock) (h : ∀ b ∈ bs, b.Valid k) :=
    take_drop_cut (fun x => decide (x = 0)) (List.replicate q 0) (layersOfBlocks 0 bs).flatten
      (by intro x hx; simp [constant_layer_bounds hx])
      (HH bs h)
  have h₁ := hf q bs hb
  have h₂ := hf q' cs hc
  change List.replicate q 0 ++ (layersOfBlocks 0 bs).flatten =
    List.replicate q' 0 ++ (layersOfBlocks 0 cs).flatten at he
  rw [he] at h₁
  refine ⟨by simpa using congrArg List.length (h₁.1.symm.trans h₂.1),?_⟩
  exact layerBlocks_injective 0 bs cs hb hc
    (canonical_layers_unique _ _ (layersOfBlocks_canonical 0 bs hb)
      (layersOfBlocks_canonical 0 cs hc) (h₁.2.symm.trans h₂.2))

end KiwiLean.Wave13_4
