import KiwiLean.R412.LPBisection

/-!
# R412: actual optimization of one rational linear form

Bisection invokes the decision algorithm with the same bit budget at
every step. The newly locked right side fits this budget too. The next
coordinate minimum can therefore be computed without any increase in
the bound or assumption about the dimension of the minimizing face.
-/

set_option autoImplicit false
namespace KiwiLean.R412.Adaptive.ExactLP

variable {ι : Type*} {m s n : ℕ} {P : System ι m} {x c : Point m} {r : Locks m}

def queryBits (m n s : ℕ) :=
  let b := depth (valueBits m n s)+3
  let d := b+2+(b+2+1)
  s + (d+(s+m)+(d+(s+m)))

lemma query_ge (m n s : ℕ) : s ≤ queryBits m n s := Nat.le_add_right ..

lemma unscale_short {q : ℚ} (hq : Short (depth (valueBits m n s)+3) q) :
    Short (queryBits m n s) (unscale m s q) := by
  have ht : Short 2 3 := by simpa using Short.nat (b := 2) (n := 3) (by decide)
  have hu : Short (s+m) ((2:ℚ)^(s+m)) := by
    exact_mod_cast Short.nat (n := 2^(s+m)) (b := s+m) le_rfl
  exact ((hq.minus ht).times hu).mono (Nat.le_add_left ..)

variable [Fintype ι] [DecidableEq ι]

def test (P : System ι m) (order : List ι) (s : ℕ) (r : Locks m) (c : Point m) (q : ℚ) :=
  let a := (c,unscale m s q) :: r
  decision (locked P a) (indices order a) (queryBits m (Fintype.card ι) s)

def minimize (P : System ι m) (order : List ι) (s : ℕ) (r : Locks m) (c : Point m) :=
  unscale m s (exactValue (test P order s r c) (valueBits m (Fintype.card ι) s))

variable {order : List ι}

lemma test_spec (ho : ∀ i, i ∈ order) (hb : P.box) (hs : P.bits s)
    (hr : FitBits r (queryBits m (Fintype.card ι) s)) (hc : ∀ j, Short s (c j))
    (q : ℚ) (hq : Short (depth (valueBits m (Fintype.card ι) s)+3) q) :
    test P order s r c q = true ↔ ∃ z, (locked P r).feasible z ∧ value s c z ≤ q := by
  have hu := query_ge m (Fintype.card ι) s
  have hm : P.bits (queryBits m (Fintype.card ι) s) :=
    fun i => ⟨(hs i).1.mono hu,fun j => ((hs i).2 j).mono hu⟩
  have ha : FitBits ((c,unscale m s q)::r) (queryBits m (Fintype.card ι) s) := by
    rw [FitBits,List.forall_mem_cons]
    exact ⟨⟨unscale_short hq,fun j => (hc j).mono hu⟩,hr⟩
  rw [test,decision_spec (indices_cover ho _) (locked_box hb _) (locked_bits hm ha)]
  exact exists_congr fun z => by rw [locked_cons,value_le_iff]

theorem minimize_spec (ho : ∀ i, i ∈ order) (hb : P.box) (hs : P.bits s)
    (H : Face P r) (hr : FitBits r (queryBits m (Fintype.card ι) s))
    (hc : ∀ j, Short s (c j)) :
    Least P r c (minimize P order s r c) ∧
    FitBits ((c,minimize P order s r c)::r) (queryBits m (Fintype.card ι) s) := by
  obtain ⟨u,hu⟩ := H.nonempty
  obtain ⟨x,hx,hb',hmin⟩ := (locked_box hb r).basic_optimum hu c
  have hx' := hb x ((locked_iff ..).mp hx).1
  obtain ⟨hl,hu'⟩ := value_bounds hc hx'
  have hd := value_den hc ((H.basic hx hb').encoded hs)
  have he : exactValue (test P order s r c) (valueBits m (Fintype.card ι) s) = value s c x := by
    apply exactValue_eq _ hl hu' hd
    intro q hq
    rw [test_spec ho hb hs hr hc q hq]
    constructor
    · rintro ⟨y,hy,hy'⟩
      exact (value_le_iff ..).mpr ((hmin y hy).trans ((value_le_iff ..).mp hy'))
    exact fun h => ⟨x,hx,h⟩
  rw [minimize,he]
  refine ⟨by rw [unscale_value]; exact ⟨⟨x,hx,rfl⟩,hmin⟩,?_⟩
  rw [FitBits,List.forall_mem_cons]
  refine ⟨⟨unscale_short ?_,fun j => (hc j).mono (query_ge ..)⟩,hr⟩
  refine (Short.combine (c := 3) hd ?_).mono (by unfold depth; omega)
  rw [abs_of_nonneg (by linarith)]
  exact hu'.trans (by norm_num)

#print axioms minimize_spec
end KiwiLean.R412.Adaptive.ExactLP
