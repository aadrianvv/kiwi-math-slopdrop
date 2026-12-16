import KiwiLean.R412.LPOracle

/-!
# R412: the exact sequence of feasibility queries for one optimum

Record the locked rows in the order in which the midpoint decisions
are made. There are exactly (m+1)(2B+3) decisions. Each query has at
most m+1 extra rows and the same polynomial coefficient budget,
despite the objectives being recovered adaptively in sequence.
-/

set_option autoImplicit false
namespace KiwiLean.R412.Adaptive.ExactLP

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

def cut (P : System ι m) (o : List ι) (s : ℕ) (r : Locks m) (c : Point m) (j : ℕ) :=
  (c, unscale m s (dyad (left (test P o s r c) j + 2) j)) :: r

def lineQueries (P : System ι m) (o : List ι) (s : ℕ) (r : Locks m) (c : Point m) :=
  (List.range (depth (valueBits m (Fintype.card ι) s))).map (cut P o s r c)

def sweepQueries (P : System ι m) (o : List ι) (s : ℕ) : List (Fin m) → Locks m → List (Locks m)
  | [], _ => []
  | i::l, r =>
    let v := minimize P o s r (unit i)
    lineQueries P o s r (unit i) ++ sweepQueries P o s l ((unit i,v)::r)

def queries (P : System ι m) (o : List ι) (s : ℕ) (c : Point m) :=
  let v := minimize P o s [] c
  lineQueries P o s [] c ++ sweepQueries P o s (List.finRange m) [(c,v)]

variable {P : System ι m} {o : List ι} {s : ℕ} {a r : Locks m} {x c : Point m}

lemma left_step (P : System ι m) (o : List ι) (s : ℕ) (r : Locks m) (c : Point m) (j : ℕ) :
    let a := cut P o s r c j
    let h := left (test P o s r c) j
    left (test P o s r c) (j+1) =
      if decision (locked P a) (indices o a) (queryBits m (Fintype.card ι) s) then
        2*h else 2*h+4 := by
  rw [left]
  rfl

lemma sweepQueries_length (P : System ι m) (o : List ι) (s : ℕ) (l : List (Fin m)) (r : Locks m) :
    (sweepQueries P o s l r).length = l.length * depth (valueBits m (Fintype.card ι) s) := by
  induction l generalizing r with
  | nil => simp [sweepQueries]
  | cons i l ih =>
    rw [sweepQueries,List.length_append,ih]
    simp [lineQueries,Nat.succ_mul,add_comm]

theorem queries_length (P : System ι m) (o : List ι) (s : ℕ) (c : Point m) :
    (queries P o s c).length = (m+1) * depth (valueBits m (Fintype.card ι) s) := by
  rw [queries,List.length_append,sweepQueries_length]
  simp [lineQueries,Nat.succ_mul,add_comm]

lemma lineQueries_bits (hr : FitBits r (queryBits m (Fintype.card ι) s))
    (hc : ∀ i, Short s (c i)) (ha : a ∈ lineQueries P o s r c) :
    a.length = r.length + 1 ∧ FitBits a (queryBits m (Fintype.card ι) s) := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
  have hh := List.mem_range.mp hj
  refine ⟨rfl,?_⟩
  rw [cut,FitBits,List.forall_mem_cons]
  refine ⟨⟨unscale_short ?_,fun i => (hc i).mono (query_ge ..)⟩,hr⟩
  exact (left_short ..).mono (by omega)

lemma sweepQueries_bits (ho : ∀ i, i ∈ o) (hb : P.box) (hs : P.bits s) (H : Face P r)
    (hr : FitBits r (queryBits m (Fintype.card ι) s)) (l : List (Fin m))
    (ha : a ∈ sweepQueries P o s l r) :
    a.length ≤ r.length + l.length ∧ FitBits a (queryBits m (Fintype.card ι) s) := by
  induction l generalizing r with
  | nil => simp [sweepQueries] at ha
  | cons i l ih =>
    rw [sweepQueries,List.mem_append] at ha
    rcases ha with ha|ha
    · obtain ⟨hl,hh⟩ := lineQueries_bits hr (unit_short i) ha
      exact ⟨by rw [hl,List.length_cons]; omega,hh⟩
    obtain ⟨hv,hr'⟩ := minimize_spec ho hb hs H hr (unit_short i)
    obtain ⟨hl,hh⟩ := ih (H.cons hb hv) hr' ha
    exact ⟨by rw [List.length_cons] at hl ⊢; omega,hh⟩

theorem queries_bits (ho : ∀ i, i ∈ o) (hb : P.box) (hs : P.bits s) (hx : P.feasible x)
    (hc : ∀ i, Short s (c i)) (ha : a ∈ queries P o s c) :
    a.length ≤ m+1 ∧ (locked P a).bits (queryBits m (Fintype.card ι) s) := by
  suffices hh : a.length ≤ m+1 ∧ FitBits a (queryBits m (Fintype.card ι) s) by
    refine ⟨hh.1,locked_bits ?_ hh.2⟩
    exact fun i => ⟨(hs i).1.mono (query_ge ..),fun j => ((hs i).2 j).mono (query_ge ..)⟩
  rw [queries,List.mem_append] at ha
  rcases ha with ha|ha
  · obtain ⟨hl,hh⟩ := lineQueries_bits (by simp [FitBits]) hc ha
    exact ⟨by simp [hl],hh⟩
  obtain ⟨hv,hr⟩ := minimize_spec ho hb hs (start_face hx) (by simp [FitBits]) hc
  obtain ⟨hl,hh⟩ := sweepQueries_bits ho hb hs ((start_face hx).cons hb hv) hr _ ha
  exact ⟨by simpa [add_comm] using hl,hh⟩

#print axioms queries_length
#print axioms queries_bits
end KiwiLean.R412.Adaptive.ExactLP
