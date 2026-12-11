import KiwiLean.Wave13_4.BlockLanguage
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sort
import Mathlib.Tactic

/-! Canonical pop-stack layers and elementary bijections for individual block data. -/

namespace KiwiLean.Wave13_4

/-- Each layer is a nonempty weakly decreasing block. The ordinary pop-all
move reverses exactly one block. The depth counts its distinct entries. -/
def GoodLayer (k : ℕ) (b : List ℕ) : Prop :=
  b ≠ [] ∧ b.Pairwise (· ≥ ·) ∧ b.toFinset.card ≤ k

def OrderedBoundary (a b : List ℕ) : Prop :=
  ∀ x ∈ a, ∀ y ∈ b, x ≤ y

def PopLayering (k : ℕ) (L : List (List ℕ)) : Prop :=
  (∀ a ∈ L, GoodLayer k a) ∧ L.IsChain OrderedBoundary

/-- A legal batch decomposition for the one-pass push/pop-all machine.
Each nonempty push batch contributes its reversal to the output. -/
def PopSortable (k : ℕ) (w : List ℕ) : Prop :=
  ∃ L : List (List ℕ), L.flatten = w ∧
    (∀ a ∈ L, a ≠ [] ∧ a.toFinset.card ≤ k) ∧
      (L.map List.reverse).flatten.Pairwise (· ≤ ·)

theorem orderedBoundary_trans {a b c : List ℕ} (h : b ≠ [])
    (hab : OrderedBoundary a b) (hbc : OrderedBoundary b c) : OrderedBoundary a c := by
  obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil b h
  exact fun x hx z hz => le_trans (hab x hx y hy) (hbc y hy z hz)

theorem pairwise_boundary_of_layers {k : ℕ} {L : List (List ℕ)}
    (h : PopLayering k L) : L.Pairwise OrderedBoundary := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.pairwise_cons]
    have ht : PopLayering k L :=
      ⟨fun b hb => h.1 b (List.mem_cons_of_mem _ hb), h.2.tail⟩
    refine ⟨?_,ih ht⟩
    cases L with
    | nil => simp
    | cons b L =>
      have hab := (List.isChain_cons_cons.mp h.2).1
      have hb := (h.1 b (by simp)).1
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact hab
      · have hbcs := (List.pairwise_cons.mp (ih ht)).1
        exact orderedBoundary_trans hb hab (hbcs c hc)

theorem pop_sortable_of_layers {k : ℕ} {L : List (List ℕ)} (h : PopLayering k L) :
    PopSortable k L.flatten := by
  refine ⟨L, rfl, fun a ha => ⟨(h.1 a ha).1, (h.1 a ha).2.2⟩, ?_⟩
  have hp := pairwise_boundary_of_layers h
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons,List.flatten_cons,List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · simpa only [List.pairwise_reverse] using (h.1 a (by simp)).2.1
    · exact ih ⟨fun b hb => h.1 b (List.mem_cons_of_mem _ hb), h.2.tail⟩
        (List.pairwise_cons.mp hp).2
    · intro x hx y hy
      obtain ⟨b,hb,hym⟩ := List.mem_flatten.mp hy
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
      exact (List.pairwise_cons.mp hp).1 c hc x (List.mem_reverse.mp hx) y (List.mem_reverse.mp hym)

theorem pop_layers_of_sortable {k : ℕ} {L : List (List ℕ)}
    (hne : ∀ a ∈ L, a ≠ [] ∧ a.toFinset.card ≤ k)
    (hs : (L.map List.reverse).flatten.Pairwise (· ≤ ·)) :
    PopLayering k L := by
  induction L with
  | nil => exact ⟨by simp, by simp⟩
  | cons a L ih =>
    simp only [List.map_cons, List.flatten_cons,List.pairwise_append] at hs
    have H := ih (fun b hb => hne b (List.mem_cons_of_mem _ hb)) hs.2.1
    refine ⟨?_, ?_⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · refine ⟨(hne b (by simp)).1, ?_, (hne b (by simp)).2⟩
        exact List.pairwise_reverse.mp hs.1
      · exact H.1 b hb
    · cases L with
      | nil => simp
      | cons b L =>
        refine List.isChain_cons_cons.mpr ⟨?_,H.2⟩
        intro x hx y hy
        exact hs.2.2 x (List.mem_reverse.mpr hx) y (by simp [hy])

theorem pop_sortable_iff_layers {k : ℕ} {w : List ℕ} :
    PopSortable k w ↔ ∃ L : List (List ℕ), L.flatten = w ∧ PopLayering k L := by
  constructor
  · rintro ⟨L,hl,hne,hs⟩
    exact ⟨L,hl,pop_layers_of_sortable hne hs⟩
  · rintro ⟨L,rfl,hl⟩
    exact pop_sortable_of_layers hl

end KiwiLean.Wave13_4

namespace KiwiLean.Wave13_4

/-- A one-pass stack execution. Stack entries are in output (top-first) order.
Every push respects the bound on distinct values; every pop empties the stack. -/
inductive PopExecution (k : ℕ) : List ℕ → List ℕ → List ℕ → Prop
  | done : PopExecution k [] [] []
  | push {a : ℕ} {input stack output : List ℕ} :
      (a :: stack).toFinset.card ≤ k →
      PopExecution k input (a::stack) output →
      PopExecution k (a::input) stack output
  | pop {input stack output : List ℕ} :
      stack ≠ [] →
      PopExecution k input [] output →
      PopExecution k input stack (stack ++ output)

theorem execution_batches {k : ℕ} {a s o : List ℕ} (h : PopExecution k a s o)
    (hs : s.toFinset.card ≤ k) :
    ∃ B : List (List ℕ), B.flatten = s.reverse ++ a ∧
      (B.map List.reverse).flatten = o ∧
      ∀ b ∈ B, b ≠ [] ∧ b.toFinset.card ≤ k := by
  induction h with
  | done => exact ⟨[],rfl,rfl,by simp⟩
  | push hb _ ih =>
    obtain ⟨B,hB,hO,hV⟩ := ih hb
    exact ⟨B,by simpa [List.reverse_cons,List.append_assoc] using hB,hO,hV⟩
  | @pop a s o hne _ ih =>
    obtain ⟨B,hB,hO,hV⟩ := ih (by simp)
    exact ⟨s.reverse :: B,by simp [hB],by simp [hO],by simpa [hne,hs] using hV⟩

theorem execution_push_all {k : ℕ} (b s a o : List ℕ)
    (hk : (b.reverse ++ s).toFinset.card ≤ k)
    (h : PopExecution k a (b.reverse ++ s) o) :
    PopExecution k (b ++ a) s o := by
  induction b generalizing s with
  | nil => exact h
  | cons x b ih =>
    have H : (b.reverse ++ x::s).toFinset.card ≤ k := by simpa [List.reverse_cons,List.append_assoc] using hk
    have H' : (x::s).toFinset.card ≤ k := le_trans
      (Finset.card_le_card (by
        intro z hz
        exact List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_toFinset.mp hz)))) H
    exact PopExecution.push H' (ih _ H (by simpa [List.reverse_cons,List.append_assoc] using h))

theorem execution_of_batches {k : ℕ} (B : List (List ℕ))
    (h : ∀ b ∈ B, b ≠ [] ∧ b.toFinset.card ≤ k) :
    PopExecution k B.flatten [] (B.map List.reverse).flatten := by
  induction B with
  | nil => exact .done
  | cons b B ih =>
    have hb := h b (by simp)
    have hR : b.reverse ≠ [] := by simpa using hb.1
    have hp := PopExecution.pop hR (ih (fun c hc => h c (List.mem_cons_of_mem _ hc)))
    exact execution_push_all b [] B.flatten (b.reverse ++ (B.map List.reverse).flatten)
      (by simpa using hb.2) (by simpa using hp)

theorem pop_sortable_iff_execution {k : ℕ} {w : List ℕ} :
    PopSortable k w ↔ ∃ out, PopExecution k w [] out ∧ out.Pairwise (· ≤ ·) := by
  constructor
  · rintro ⟨B,rfl,hB,hS⟩
    exact ⟨_,execution_of_batches B hB,hS⟩
  · rintro ⟨out,hE,hO⟩
    obtain ⟨B,hB,hS,hV⟩ := execution_batches hE (by simp)
    exact ⟨B,hB,hV,hS.symm ▸ hO⟩

end KiwiLean.Wave13_4

namespace KiwiLean.Wave13_4

/-- At each later position the bit records whether the current entry differs
from its predecessor. -/
def dropBits (x : ℕ) : List ℕ → List Bool
  | [] => []
  | y :: ys => decide (x ≠ y) :: dropBits y ys

/-- The values reached at the marked descents. -/
def dropValues (x : ℕ) : List ℕ → List ℕ
  | [] => []
  | y :: ys => if x = y then dropValues y ys else y :: dropValues y ys

/-- Expand a lead value, followed by value changes and drop-position bits. -/
def expandLayer : List Bool → ℕ → List ℕ → List ℕ
  | [], x, _ => [x]
  | false :: bs, x, ds => x :: expandLayer bs x ds
  | true :: bs, x, [] => x :: expandLayer bs x []
  | true :: bs, x, y :: ys => x :: expandLayer bs y ys

theorem dropBits_length (x : ℕ) (u : List ℕ) : (dropBits x u).length = u.length := by
  induction u generalizing x with
  | nil => rfl
  | cons y ys ih => simp [dropBits,ih]

theorem dropValues_length (x : ℕ) (u : List ℕ) :
    (dropValues x u).length = markCount (dropBits x u) := by
  induction u generalizing x with
  | nil => rfl
  | cons y ys ih =>
    by_cases h : x = y <;> simp [dropValues,dropBits,markCount_cons,h,ih,Nat.add_comm]

theorem expandLayer_encode (x : ℕ) (u : List ℕ) :
    expandLayer (dropBits x u) x (dropValues x u) = x :: u := by
  induction u generalizing x with
  | nil => rfl
  | cons y ys ih =>
    by_cases h : x = y
    · subst y
      simp [dropValues,dropBits,expandLayer,ih]
    · simp [dropValues,dropBits,expandLayer,h,ih]

theorem expandLayer_length (b : List Bool) (x : ℕ) (d : List ℕ) :
    (expandLayer b x d).length = b.length + 1 := by
  induction b generalizing x d with
  | nil => rfl
  | cons a b ih =>
    cases a <;> cases d <;> simp [expandLayer,ih]

theorem expandLayer_head (b : List Bool) (x : ℕ) (ds : List ℕ) :
    ∃ ys, expandLayer b x ds = x :: ys := by
  cases b with
  | nil => exact ⟨[],rfl⟩
  | cons a bs => cases a <;> cases ds <;> exact ⟨_,rfl⟩

theorem expandLayer_decode (bs : List Bool) (x : ℕ) (ds : List ℕ)
    (hlen : ds.length = markCount bs)
    (hd : (x :: ds).Pairwise (· > ·)) :
    ∃ u, expandLayer bs x ds = x :: u ∧ dropBits x u = bs ∧ dropValues x u = ds := by
  induction bs generalizing x ds with
  | nil =>
    have h : ds = [] := List.length_eq_zero_iff.mp hlen
    subst ds
    exact ⟨[],rfl,rfl,rfl⟩
  | cons b bs ih =>
    rw [markCount_cons] at hlen
    cases b
    · have hlen' : ds.length = markCount bs := by simpa using hlen
      obtain ⟨u,hu,hb,hv⟩ := ih x ds hlen' hd
      exact ⟨x :: u, by simp [expandLayer,hu], by simp [dropBits,hb],
        by simp [dropValues,hv]⟩
    · cases ds with
      | nil => simp at hlen; omega
      | cons y ys =>
        have hxy : x > y := (List.pairwise_cons.mp hd).1 y (by simp)
        have hlen' : ys.length = markCount bs := by simp at hlen; omega
        obtain ⟨u,hu,hb,hv⟩ := ih y ys hlen' (List.pairwise_cons.mp hd).2
        exact ⟨y :: u, by simp [expandLayer,hu], by simp [dropBits,hb,ne_of_gt hxy],
          by simp [dropValues,hv,ne_of_gt hxy]⟩

theorem mem_expandLayer {b : List Bool} {x : ℕ} {d : List ℕ} {y : ℕ}
    (hy : y ∈ expandLayer b x d) : y ∈ x :: d := by
  induction b generalizing x d with
  | nil =>
    simp [expandLayer] at hy
    exact List.mem_cons.mpr (Or.inl hy)
  | cons bit bs ih =>
    cases bit with
    | false =>
      rw [expandLayer] at hy
      rcases List.mem_cons.mp hy with rfl | hy
      · simp
      · exact ih hy
    | true =>
      cases d with
      | nil =>
        rw [expandLayer] at hy
        rcases List.mem_cons.mp hy with rfl | hy
        · simp
        · exact ih hy
      | cons a d =>
        rw [expandLayer] at hy
        rcases List.mem_cons.mp hy with rfl | hy
        · simp
        · exact List.mem_cons_of_mem _ (ih hy)

theorem expandLayer_decreasing (b : List Bool) (x : ℕ) (ds : List ℕ)
    (hd : (x :: ds).Pairwise (· > ·)) :
    (expandLayer b x ds).Pairwise (· ≥ ·) := by
  induction b generalizing x ds with
  | nil => simp [expandLayer]
  | cons bit bs ih =>
    cases bit
    · rw [expandLayer,List.pairwise_cons]
      refine ⟨?_,ih x ds hd⟩
      intro y hy
      rcases List.mem_cons.mp (mem_expandLayer hy) with rfl | hy
      · exact le_rfl
      · exact le_of_lt ((List.pairwise_cons.mp hd).1 y hy)
    · cases ds with
      | nil =>
        rw [expandLayer,List.pairwise_cons]
        exact ⟨fun y hy => le_of_eq (by simpa using mem_expandLayer hy),ih x [] hd⟩
      | cons y ys =>
        rw [expandLayer,List.pairwise_cons]
        exact ⟨fun z hz => le_of_lt ((List.pairwise_cons.mp hd).1 z (mem_expandLayer hz)),
          ih y ys (List.pairwise_cons.mp hd).2⟩

theorem mem_dropValues (x : ℕ) (u : List ℕ) {z : ℕ} (h : z ∈ dropValues x u) : z ∈ u := by
  induction u generalizing x with
  | nil => simp [dropValues] at h
  | cons y ys ih =>
    by_cases hxy : x = y
    · simp only [dropValues, ite_eq_left hxy] at h
      exact List.mem_cons_of_mem _ (ih _ h)
    · simp only [dropValues, ite_eq_right hxy] at h
      exact (List.mem_cons.mp h).elim (fun h => h ▸ List.mem_cons_self ..)
        (fun h => List.mem_cons_of_mem _ (ih _ h))

theorem dropValues_decreasing (x : ℕ) (u : List ℕ) (h : (x :: u).Pairwise (· ≥ ·)) :
    (x :: dropValues x u).Pairwise (· > ·) := by
  induction u generalizing x with
  | nil => simp [dropValues]
  | cons y ys ih =>
    have h' := (List.pairwise_cons.mp h).2
    have H := ih y h'
    by_cases hh : x = y
    · simpa [dropValues,hh] using H
    · rw [dropValues,ite_eq_right hh,List.pairwise_cons]
      refine ⟨?_,H⟩
      intro z hz
      have hy : x > y := lt_of_le_of_ne ((List.pairwise_cons.mp h).1 y (by simp)) (Ne.symm hh)
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hy
      · exact lt_trans ((List.pairwise_cons.mp H).1 z hz) hy

end KiwiLean.Wave13_4

namespace KiwiLean.Wave13_4

def maskPick (lo : ℕ) : List Bool → List ℕ
  | [] => []
  | b :: bs => if b then lo :: maskPick (lo+1) bs else maskPick (lo+1) bs

def maskFor (xs : List ℕ) (lo : ℕ) : ℕ → List Bool
  | 0 => []
  | n+1 => decide (lo ∈ xs) :: maskFor xs (lo+1) n

theorem maskFor_length (xs : List ℕ) (lo d : ℕ) : (maskFor xs lo d).length = d := by
  induction d generalizing lo with
  | zero => rfl
  | succ d ih => simp [maskFor,ih]

theorem maskPick_length (lo : ℕ) (bs : List Bool) :
    (maskPick lo bs).length = markCount bs := by
  induction bs generalizing lo with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp [maskPick,markCount_cons,ih,Nat.add_comm]

theorem mem_maskPick_bounds {lo : ℕ} {bs : List Bool} {z : ℕ} (h : z ∈ maskPick lo bs) :
    lo ≤ z ∧ z < lo + bs.length := by
  induction bs generalizing lo with
  | nil => simp [maskPick] at h
  | cons b bs ih =>
    cases b with
    | false =>
      simp only [maskPick,Bool.false_eq_true,ite_false] at h
      have hh := ih h
      simp only [List.length_cons]
      omega
    | true =>
      simp only [maskPick,ite_true,List.mem_cons] at h
      rcases h with rfl | h
      · simp
      · have hh := ih h
        simp only [List.length_cons]
        omega

theorem maskPick_lt (lo : ℕ) (bs : List Bool) : (maskPick lo bs).Pairwise (· < ·) := by
  induction bs generalizing lo with
  | nil => simp [maskPick]
  | cons b bs ih =>
    cases b
    · simpa [maskPick] using ih (lo+1)
    · simp only [maskPick,ite_true,List.pairwise_cons]
      exact ⟨fun _ h => (mem_maskPick_bounds h).1,ih _⟩

theorem mem_maskPick_maskFor (xs : List ℕ) (lo d z : ℕ) :
    z ∈ maskPick lo (maskFor xs lo d) ↔ z ∈ xs ∧ lo ≤ z ∧ z < lo+d := by
  induction d generalizing lo with
  | zero => simp [maskFor,maskPick]
  | succ d ih =>
    rw [maskFor,maskPick]
    by_cases h : lo ∈ xs
    · simp only [decide_eq_true h,ite_true,List.mem_cons,ih]
      by_cases hz : z = lo
      · simp [hz,h]
      · simp only [hz,false_or,and_congr_right_iff]
        intro _
        omega
    · simp only [decide_eq_false h,Bool.false_eq_true,ite_false,ih,and_congr_right_iff]
      intro he
      have hz : z ≠ lo := by rintro rfl; contradiction
      omega

theorem maskPick_maskFor (xs : List ℕ) (lo d : ℕ)
    (hs : xs.Pairwise (· < ·)) (hb : ∀ z ∈ xs, lo ≤ z ∧ z < lo+d) :
    maskPick lo (maskFor xs lo d) = xs := by
  apply List.Subset.antisymm_of_pairwise (maskPick_lt _ _) hs
  · intro z hz
    exact ((mem_maskPick_maskFor _ _ _ _).mp hz).1
  · intro z hz
    exact (mem_maskPick_maskFor _ _ _ _).mpr ⟨hz,hb z hz⟩

theorem maskFor_maskPick (lo : ℕ) (bs : List Bool) :
    maskFor (maskPick lo bs) lo bs.length = bs := by
  induction bs generalizing lo with
  | nil => rfl
  | cons b bs ih =>
    have H (z : ℕ) (hz : lo < z) :
        (z ∈ lo :: maskPick (lo+1) bs) ↔ z ∈ maskPick (lo+1) bs := by
      simp [ne_of_gt hz]
    have he (d a : ℕ) (ha : lo < a) :
        maskFor (lo :: maskPick (lo+1) bs) a d = maskFor (maskPick (lo+1) bs) a d := by
      induction d generalizing a with
      | zero => rfl
      | succ d hh => simp [maskFor,H a ha,hh (a+1) (by omega)]
    cases b
    · have hnot : lo ∉ maskPick (lo+1) bs := fun h =>
        (Nat.not_succ_le_self lo) (mem_maskPick_bounds h).1
      simp only [maskPick,Bool.false_eq_true,ite_false,List.length_cons,maskFor,
        decide_eq_false hnot, ih]
    · simp only [maskPick,ite_true,List.length_cons,maskFor,List.mem_cons_self,
        decide_true,he bs.length (lo+1) (by omega),ih]

end KiwiLean.Wave13_4

namespace KiwiLean.Wave13_4

def AscentBoundary (a b : List ℕ) : Prop :=
  ∃ x y, a.getLast? = some x ∧ b.head? = some y ∧ x < y

def CanonicalPopLayering (k : ℕ) (L : List (List ℕ)) : Prop :=
  PopLayering k L ∧ L.IsChain AscentBoundary

theorem layer_head_max {b : List ℕ} (h : b.Pairwise (· ≥ ·)) {x : ℕ}
    (hx : b.head? = some x) {y : ℕ} (hy : y ∈ b) : y ≤ x := by
  cases b with
  | nil => simp at hx
  | cons a t =>
    have H : a = x := Option.some.inj hx
    subst x
    rcases List.mem_cons.mp hy with rfl | hy
    · exact le_rfl
    · exact (List.pairwise_cons.mp h).1 _ hy

theorem layer_last_min {b : List ℕ} (h : b.Pairwise (· ≥ ·)) {x : ℕ}
    (hx : b.getLast? = some x) {y : ℕ} (hy : y ∈ b) : x ≤ y := by
  have H := List.pairwise_reverse.mpr h
  have hd : b.reverse.head? = some x := by simpa using hx
  classical
  cases hR : b.reverse with
  | nil => simp [hR] at hd
  | cons a t =>
    rw [hR] at H hd
    have Hxy : a = x := Option.some.inj hd
    subst x
    have hy' : y ∈ a :: t := hR ▸ List.mem_reverse.mpr hy
    rcases List.mem_cons.mp hy' with rfl | hy'
    · exact le_rfl
    · exact (List.pairwise_cons.mp H).1 _ hy'

theorem option_head_mem {l : List ℕ} {a : ℕ} (h : l.head? = some a) : a ∈ l := by
  cases l with
  | nil => simp at h
  | cons b l => exact (Option.some.inj h : b = a) ▸ List.mem_cons_self ..

theorem option_last_mem {l : List ℕ} {a : ℕ} (h : l.getLast? = some a) : a ∈ l := by
  apply List.mem_reverse.mp
  apply option_head_mem
  simpa using h

theorem constant_layer_merge {k : ℕ} {a b : List ℕ} (ha : GoodLayer k a)
    (hb : GoodLayer k b) (h : OrderedBoundary a b) (hf : ¬AscentBoundary a b) :
    GoodLayer k (a ++ b) := by
  obtain ⟨x,hx⟩ : ∃ x, a.getLast? = some x := ⟨a.getLast ha.1, List.getLast?_eq_some_getLast ha.1⟩
  obtain ⟨y,hy⟩ : ∃ y, b.head? = some y := ⟨b.head hb.1, List.head?_eq_some_head hb.1⟩
  have hh : x = y := le_antisymm (h x (option_last_mem hx) y (option_head_mem hy))
    (le_of_not_gt (fun z => hf ⟨x,y,hx,hy,z⟩))
  have hA (z : ℕ) (hz : z ∈ a) : z = y :=
    le_antisymm (h _ hz _ (option_head_mem hy)) (hh ▸ layer_last_min ha.2.1 hx hz)
  have hB (z : ℕ) (hz : z ∈ b) : z = y :=
    le_antisymm (layer_head_max hb.2.1 hy hz) (hh ▸ h x (option_last_mem hx) z hz)
  refine ⟨by simp [ha.1], List.pairwise_append.mpr ⟨ha.2.1,hb.2.1,?_⟩, ?_⟩
  · intro z hz t ht
    rw [hA _ hz,hB _ ht]
  · have hs : (a ++ b).toFinset = b.toFinset := by
      ext z
      simp only [List.mem_toFinset,List.mem_append]
      exact ⟨fun h => h.elim (fun hz => hA z hz ▸ option_head_mem hy) id, Or.inr⟩
    rw [hs]
    exact hb.2.2

theorem canonical_layers_exist {k : ℕ} (L : List (List ℕ)) (h : PopLayering k L) :
    ∃ B, B.flatten = L.flatten ∧ CanonicalPopLayering k B := by
  induction L with
  | nil => exact ⟨[],rfl,⟨⟨by simp,by simp⟩,by simp⟩⟩
  | cons a L ih =>
    have htail : PopLayering k L :=
      ⟨fun b hb => h.1 b (List.mem_cons_of_mem _ hb),h.2.tail⟩
    obtain ⟨B,hB,hCB⟩ := ih htail
    have ha := h.1 a (by simp)
    have hcross : ∀ b ∈ B, OrderedBoundary a b := by
      intro b hb x hx y hy
      have hyB : y ∈ B.flatten := List.mem_flatten.mpr ⟨b,hb,hy⟩
      rw [hB] at hyB
      obtain ⟨c,hc,hyc⟩ := List.mem_flatten.mp hyB
      exact (List.pairwise_cons.mp (pairwise_boundary_of_layers h)).1 c hc x hx y hyc
    cases B with
    | nil =>
      exact ⟨[a],by simp [← hB],⟨⟨by simpa using ha, by simp⟩,by simp⟩⟩
    | cons b B =>
      have hb := hCB.1.1 b (by simp)
      have hab := hcross b (by simp)
      by_cases hAsc : AscentBoundary a b
      · refine ⟨a :: b :: B,by simpa using congrArg (a ++ ·) hB,⟨⟨?_,?_⟩,?_⟩⟩
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · exact ha
          · exact hCB.1.1 c hc
        · exact List.isChain_cons_cons.mpr ⟨hab,hCB.1.2⟩
        · exact List.isChain_cons_cons.mpr ⟨hAsc,hCB.2⟩
      · have ham := constant_layer_merge ha hb hab hAsc
        refine ⟨(a ++ b) :: B,by simpa [List.append_assoc] using congrArg (a ++ ·) hB,
          ⟨⟨?_,?_⟩,?_⟩⟩
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · exact ham
          · exact hCB.1.1 c (List.mem_cons_of_mem _ hc)
        · cases B with
          | nil => simp
          | cons c B =>
            have hbc := (List.isChain_cons_cons.mp hCB.1.2).1
            refine List.isChain_cons_cons.mpr ⟨?_, hCB.1.2.tail⟩
            intro x hx y hy
            rcases List.mem_append.mp hx with hx | hx
            · exact hcross c (by simp) x hx y hy
            · exact hbc x hx y hy
        · cases B with
          | nil => simp
          | cons c B =>
            obtain ⟨x,y,hx,hy,hxy⟩ := (List.isChain_cons_cons.mp hCB.2).1
            have hh : (a ++ b).getLast? = some x :=
              List.mem_getLast?_append_of_mem_getLast? hx
            exact List.isChain_cons_cons.mpr ⟨⟨x,y,hh,hy,hxy⟩, hCB.2.tail⟩

/-- The maximal initial weakly decreasing segment. -/
def firstLayer : List ℕ → List ℕ
  | [] => []
  | [x] => [x]
  | x :: y :: ys => if y ≤ x then x :: firstLayer (y :: ys) else [x]

theorem firstLayer_eq {a r : List ℕ} (hne : a ≠ []) (hs : a.Pairwise (· ≥ ·))
    (ha : r = [] ∨ AscentBoundary a r) : firstLayer (a ++ r) = a := by
  induction a with
  | nil => exact (hne rfl).elim
  | cons x a ih =>
    cases a with
    | nil =>
      rcases ha with rfl | ⟨z,t,hz,ht,hzt⟩
      · rfl
      · have he : x = z := Option.some.inj hz
        subst z
        cases r with
        | nil => simp at ht
        | cons y ys =>
          have he : y = t := Option.some.inj ht
          subst t
          simp [firstLayer,not_le_of_gt hzt]
    | cons y ys =>
      have hxy : y ≤ x := (List.pairwise_cons.mp hs).1 _ (by simp)
      have hr : r = [] ∨ AscentBoundary (y :: ys) r := by
        rcases ha with h | ⟨z,t,hz,ht,hzt⟩
        · exact Or.inl h
        · exact Or.inr ⟨z,t,by simpa using hz,ht,hzt⟩
      simp only [List.cons_append,firstLayer,ite_eq_left hxy,List.cons.injEq,true_and]
      exact ih (by simp) (List.pairwise_cons.mp hs).2 hr

theorem canonical_firstLayer {k : ℕ} {a : List ℕ} {B : List (List ℕ)}
    (h : CanonicalPopLayering k (a :: B)) : firstLayer (a :: B).flatten = a := by
  have ha := h.1.1 a (by simp)
  simp only [List.flatten_cons]
  apply firstLayer_eq ha.1 ha.2.1
  cases B with
  | nil => exact Or.inl rfl
  | cons b B =>
    obtain ⟨x,y,hx,hy,hxy⟩ := (List.isChain_cons_cons.mp h.2).1
    have H : (b :: B).flatten.head? = some y := by
      exact List.mem_head?_append_of_mem_head? (by simpa using hy)
    exact Or.inr ⟨x,y,hx,H,hxy⟩

theorem canonical_tail {k : ℕ} {a : List ℕ} {B : List (List ℕ)}
    (h : CanonicalPopLayering k (a :: B)) : CanonicalPopLayering k B :=
  ⟨⟨fun b hb => h.1.1 b (List.mem_cons_of_mem _ hb),h.1.2.tail⟩,h.2.tail⟩

theorem canonical_layers_unique {k : ℕ} (L B : List (List ℕ)) (hL : CanonicalPopLayering k L)
    (hB : CanonicalPopLayering k B) (h : L.flatten = B.flatten) : L = B := by
  induction L generalizing B with
  | nil =>
    cases B with
    | nil => rfl
    | cons b B =>
      have hb := (hB.1.1 b (by simp)).1
      have hh := congrArg List.length h
      simp only [List.flatten_nil,List.length_nil,List.flatten_cons,List.length_append] at hh
      exact (hb (List.length_eq_zero_iff.mp (by omega))).elim
  | cons a L ih =>
    cases B with
    | nil =>
      have ha := (hL.1.1 a (by simp)).1
      have hh := congrArg List.length h
      simp only [List.flatten_nil,List.length_nil,List.flatten_cons,List.length_append] at hh
      exact (ha (List.length_eq_zero_iff.mp (by omega))).elim
    | cons b B =>
      have hh := congrArg firstLayer h
      rw [canonical_firstLayer hL,canonical_firstLayer hB] at hh
      subst b
      have hs : L.flatten = B.flatten := List.append_cancel_left h
      rw [ih B (canonical_tail hL) (canonical_tail hB) hs]

theorem pop_sortable_iff_canonical {k : ℕ} {w : List ℕ} :
    PopSortable k w ↔ ∃! L : List (List ℕ), L.flatten = w ∧ CanonicalPopLayering k L := by
  constructor
  · intro h
    obtain ⟨L,hl,hL⟩ := pop_sortable_iff_layers.mp h
    obtain ⟨B,hb,hB⟩ := canonical_layers_exist L hL
    rw [hl] at hb
    exact ⟨B,⟨hb,hB⟩,fun C hC => canonical_layers_unique C B hC.2 hB (hC.1.trans hb.symm)⟩
  · rintro ⟨L,⟨hl,hL⟩,_⟩
    exact pop_sortable_iff_layers.mpr ⟨L,hl,hL.1⟩

end KiwiLean.Wave13_4

namespace KiwiLean.Wave13_4

theorem mem_dropValues_cons (x : ℕ) (u : List ℕ) : ∀ z,
    z ∈ x :: dropValues x u ↔ z ∈ x :: u := by
  induction u generalizing x with
  | nil => simp [dropValues]
  | cons y ys ih =>
    intro z
    by_cases h : x = y
    · subst y
      simpa [dropValues] using ih x z
    · simpa only [dropValues,ite_eq_right h,List.mem_cons] using
        or_congr_right (a := z = x) (ih y z)

theorem layer_card (x : ℕ) (u : List ℕ) (hs : (x :: u).Pairwise (· ≥ ·)) :
    (x :: u).toFinset.card = 1 + markCount (dropBits x u) := by
  have H : (x :: u).toFinset = (x :: dropValues x u).toFinset := by
    ext z
    simp only [List.mem_toFinset]
    exact (mem_dropValues_cons x u z).symm
  rw [H,List.toFinset_card_of_nodup (dropValues_decreasing x u hs).nodup]
  simp [dropValues_length,Nat.add_comm]

/-- Consecutive canonical layers with identical largest entry are possible
only if the later layer is constant and the earlier one dropped. -/
theorem equal_peak_of_canonical {k x : ℕ} {a b : List ℕ}
    (_ha : GoodLayer k (x :: a)) (hb : GoodLayer k (x :: b))
    (h : OrderedBoundary (x :: a) (x :: b)) (hs : AscentBoundary (x :: a) (x :: b)) :
    (∀ y ∈ b, y = x) ∧ dropValues x a ≠ [] := by
  constructor
  · intro y hy
    exact le_antisymm (layer_head_max hb.2.1 rfl (List.mem_cons_of_mem _ hy))
      (h x (by simp) y (by simp [hy]))
  · intro hn
    obtain ⟨z,t,hz,ht,hzt⟩ := hs
    have htx : x = t := Option.some.inj ht
    subst t
    have hza := option_last_mem hz
    have hzz := (mem_dropValues_cons x a z).mpr hza
    simp [hn] at hzz
    omega

theorem eq_replicate_of_const (l : List ℕ) (x : ℕ) (h : ∀ y ∈ l, y = x) :
    l = List.replicate l.length x := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    have hy := h y (by simp)
    have ht := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    rw [List.length_cons, List.replicate_succ,← ht,hy]

noncomputable def encodePrincipal (lo x : ℕ) (u : List ℕ) (r : ℕ) : PopBlock :=
  ⟨maskFor (dropValues x u).reverse lo (x-lo),dropBits x u,r⟩

noncomputable def PopBlock.principal (lo : ℕ) (b : PopBlock) : List ℕ :=
  expandLayer b.ups (lo+b.downs.length) (maskPick lo b.downs).reverse

theorem encodePrincipal_valid {lo x : ℕ} {u : List ℕ} {r k : ℕ}
    (hlt : lo < x) (ha : GoodLayer k (x :: u)) (hb : ∀ z ∈ u, lo ≤ z)
    (hr : r ≠ 0 → dropValues x u ≠ []) :
    (encodePrincipal lo x u r).Valid k := by
  have hD := dropValues_decreasing x u ha.2.1
  have hm := maskPick_maskFor (dropValues x u).reverse lo (x-lo)
    (List.pairwise_reverse.mpr (List.pairwise_cons.mp hD).2)
    (fun z hz => by
      have hh := List.mem_reverse.mp hz
      have H := (List.pairwise_cons.mp hD).1 z hh
      have H2 := hb z (mem_dropValues _ _ hh)
      omega)
  have he := congrArg List.length hm
  rw [maskPick_length,List.length_reverse,dropValues_length] at he
  refine ⟨?_,he,?_,?_⟩
  · intro hz
    have hlen := maskFor_length (dropValues x u).reverse lo (x-lo)
    change maskFor (dropValues x u).reverse lo (x-lo) = [] at hz
    rw [hz] at hlen
    simp at hlen
    omega
  · dsimp [encodePrincipal]
    rw [he]
    have hn := ha.2.2
    rw [layer_card x u ha.2.1] at hn
    omega
  · intro h
    dsimp [encodePrincipal]
    rw [he,← dropValues_length]
    exact List.length_pos_iff.mpr (hr h)

theorem encodePrincipal_roundtrip {lo x : ℕ} {u : List ℕ} {r : ℕ}
    (hlt : lo ≤ x) (ha : (x :: u).Pairwise (· ≥ ·)) (hb : ∀ z ∈ u, lo ≤ z) :
    (encodePrincipal lo x u r).principal lo = x :: u := by
  have hD := dropValues_decreasing x u ha
  have hm := maskPick_maskFor (dropValues x u).reverse lo (x-lo)
    (List.pairwise_reverse.mpr (List.pairwise_cons.mp hD).2)
    (fun z hz => by
      have hh := List.mem_reverse.mp hz
      have H := (List.pairwise_cons.mp hD).1 z hh
      have H2 := hb z (mem_dropValues _ _ hh)
      omega)
  simp only [PopBlock.principal,encodePrincipal,maskFor_length,Nat.add_sub_of_le hlt,hm,
    List.reverse_reverse,expandLayer_encode]

end KiwiLean.Wave13_4

namespace KiwiLean.Wave13_4

def PopBlock.peak (b : PopBlock) (lo : ℕ) : ℕ := lo + b.downs.length

noncomputable def PopBlock.layers (b : PopBlock) (lo : ℕ) : List (List ℕ) :=
  b.principal lo :: (if b.repeats = 0 then [] else [List.replicate b.repeats (b.peak lo)])

noncomputable def layersOfBlocks (lo : ℕ) : List PopBlock → List (List ℕ)
  | [] => []
  | b :: bs => b.layers lo ++ layersOfBlocks (b.peak lo) bs

theorem PopBlock.principal_shape (b : PopBlock) (lo : ℕ) :
    ∃ ys, b.principal lo = b.peak lo :: ys :=
  expandLayer_head _ _ _

theorem PopBlock.principal_head (b : PopBlock) (lo : ℕ) :
    (b.principal lo).head? = some (b.peak lo) := by
  obtain ⟨u,hu⟩ := b.principal_shape lo
  simp [hu]

theorem PopBlock.principal_bounds (b : PopBlock) (lo : ℕ) {y : ℕ}
    (hy : y ∈ b.principal lo) : lo ≤ y ∧ y ≤ b.peak lo := by
  have H := mem_expandLayer hy
  rcases List.mem_cons.mp H with h | h
  · subst y
    simp [PopBlock.peak]
  · have hb := mem_maskPick_bounds (List.mem_reverse.mp h)
    exact ⟨hb.1,le_of_lt hb.2⟩

theorem PopBlock.principal_strictDrops (b : PopBlock) (lo : ℕ) :
    (b.peak lo :: (maskPick lo b.downs).reverse).Pairwise (· > ·) := by
  refine List.pairwise_cons.mpr ⟨?_,List.pairwise_reverse.mpr (maskPick_lt _ _)⟩
  intro z hz
  exact (mem_maskPick_bounds (List.mem_reverse.mp hz)).2

theorem PopBlock.principal_valid {b : PopBlock} {k : ℕ} (h : b.Valid k) (lo : ℕ) :
    GoodLayer k (b.principal lo) := by
  obtain ⟨_,he,hk,_⟩ := h
  have hD := b.principal_strictDrops lo
  obtain ⟨ys,hy,hB,_⟩ := expandLayer_decode b.ups (b.peak lo) (maskPick lo b.downs).reverse
    (by rw [List.length_reverse,maskPick_length,he]) hD
  change b.principal lo = _ at hy
  have hs : (b.principal lo).Pairwise (· ≥ ·) := expandLayer_decreasing _ _ _ hD
  refine ⟨by simp [hy],hs,?_⟩
  rw [hy,layer_card _ _ (hy ▸ hs),hB,← he]
  omega

theorem PopBlock.peak_strict {b : PopBlock} {k : ℕ} (h : b.Valid k) (lo : ℕ) :
    lo < b.peak lo := by
  have hp := List.length_pos_iff.mpr h.1
  unfold PopBlock.peak
  omega

theorem PopBlock.encode_decode {b : PopBlock} {k : ℕ} (h : b.Valid k) (lo : ℕ) :
    ∃ ys, b.principal lo = b.peak lo :: ys ∧ encodePrincipal lo (b.peak lo) ys b.repeats = b := by
  obtain ⟨_,he,_,_⟩ := h
  have hD := b.principal_strictDrops lo
  obtain ⟨ys,hy,hB,hV⟩ := expandLayer_decode b.ups (b.peak lo) (maskPick lo b.downs).reverse
    (by rw [List.length_reverse,maskPick_length,he]) hD
  refine ⟨ys,hy,?_⟩
  cases b with
  | mk ds us r =>
    simp only [encodePrincipal,PopBlock.peak] at *
    rw [hB,hV,List.reverse_reverse,Nat.add_sub_cancel_left,maskFor_maskPick]

theorem PopBlock.repeat_ascent {b : PopBlock} {k : ℕ} (h : b.Valid k) (lo : ℕ)
    (hr : b.repeats ≠ 0) : AscentBoundary (b.principal lo) (List.replicate b.repeats (b.peak lo)) := by
  have hD := b.principal_strictDrops lo
  obtain ⟨u,hu,hB,hV⟩ := expandLayer_decode b.ups (b.peak lo) (maskPick lo b.downs).reverse
    (by rw [List.length_reverse,maskPick_length,h.2.1]) hD
  have hy : (maskPick lo b.downs).reverse ≠ [] := by
    have H := h.2.2.2 hr
    rw [← maskPick_length lo b.downs, ← List.length_reverse] at H
    exact List.length_pos_iff.mp H
  have Hlt : ∃ y ∈ u, y < b.peak lo := by
    obtain ⟨y,hy'⟩ := List.exists_mem_of_ne_nil _ hy
    refine ⟨y,mem_dropValues _ _ (hV.symm ▸ hy'),?_⟩
    exact (List.pairwise_cons.mp hD).1 y hy'
  obtain ⟨y,huy,hylt⟩ := Hlt
  change b.principal lo = _ at hu
  have hG := b.principal_valid h lo
  let z := (b.principal lo).getLast hG.1
  have hz : (b.principal lo).getLast? = some z := List.getLast?_eq_some_getLast hG.1
  have hzy : z ≤ y := layer_last_min hG.2.1 hz (hu.symm ▸ List.mem_cons_of_mem _ huy)
  exact ⟨z,b.peak lo,hz,by cases hR : b.repeats <;> simp_all [List.replicate_succ],lt_of_le_of_lt hzy hylt⟩

end KiwiLean.Wave13_4
