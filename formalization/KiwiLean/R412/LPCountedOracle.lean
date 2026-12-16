import KiwiLean.R412.LPCountedSearch

/-!
# R412: the complete basic LP optimizer with counted row tests

The explicit executable optimizer stores each rescaled matrix and each
perceptron accumulator in finite tables. The upper bound below counts
one test per inspected row in the strict-feasibility routine, including
unsuccessful scans, all bisections and all coordinate minima. Its
arguments are dimension, row count, enumeration length, coefficient
width and objective width. No optimum or geometric witness is required
for the bound on this execution count.
-/

set_option autoImplicit false
namespace KiwiLean.R412.Adaptive.ExactLP

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

def countedSweep (P : System ι m) (o : List ι) (s : ℕ) :
    List (Fin m) → Locks m → Point m × ℕ
  | [], _ => (0,0)
  | i::l, r =>
    let v := countedMin P o s r (unit i)
    let y := countedSweep P o s l ((unit i,v.1)::r)
    (Function.update y.1 i v.1,v.2+y.2)

def countedSelect (P : System ι m) (o : List ι) (s : ℕ) (c : Point m) :=
  let v := countedMin P o s [] c
  let y := countedSweep P o s (List.finRange m) [(c,v.1)]
  (y.1,v.2+y.2)

def countedOracle (P : System ι m) (o : List ι) (s : ℕ) (c : Point m) :=
  countedSelect P o (s+inputBits c) c

variable {o : List ι} {r : Locks m} {c : Point m}

lemma countedSweep_spec (ho : ∀ i, i ∈ o) (P : System ι m) (s : ℕ)
    (l : List (Fin m)) (hr : r.length + l.length ≤ m+1) :
    (countedSweep P o s l r).1 = sweep P o s l r ∧
    (countedSweep P o s l r).2 ≤ l.length * lineCount m (Fintype.card ι) o.length s := by
  induction l generalizing r with
  | nil => simp [countedSweep,sweep]
  | cons i l ih =>
    rw [List.length_cons] at hr
    have hu := countedMin_spec ho (show r.length ≤ m by omega) P s (unit i)
    have hv := ih (r := (unit i,minimize P o s r (unit i))::r) (by rw [List.length_cons]; omega)
    rw [countedSweep,sweep,List.length_cons,Nat.succ_mul,add_comm (l.length*_ : ℕ)]
    simp only [hu.1,hv.1]
    exact ⟨trivial,Nat.add_le_add hu.2 hv.2⟩

theorem countedSelect_spec (ho : ∀ i, i ∈ o) (P : System ι m) (s : ℕ) (c : Point m) :
    (countedSelect P o s c).1 = select P o s c ∧
    (countedSelect P o s c).2 ≤ (m+1) * lineCount m (Fintype.card ι) o.length s := by
  have hu := countedMin_spec ho (r := []) (by simp) P s c
  have hv := countedSweep_spec ho P s (List.finRange m) (r := [(c,minimize P o s [] c)])
    (by simp [add_comm])
  rw [List.length_finRange] at hv
  rw [countedSelect,select,Nat.succ_mul,add_comm (m*_ : ℕ)]
  simp only [hu.1]
  exact ⟨hv.1,Nat.add_le_add hu.2 hv.2⟩

def rowTests (m n ℓ s w : ℕ) := (m+1) * lineCount m n ℓ (s + m*(w+1))

lemma lineCount_mono {s t : ℕ} (ht : s ≤ t) (m n ℓ : ℕ) :
    lineCount m n ℓ s ≤ lineCount m n ℓ t := by
  unfold lineCount testCount innerCount outerCount Rescale.rounds Rescale.passes budget slackBits
    queryBits depth valueBits vertexBits
  dsimp only
  gcongr

theorem countedOracle_spec (ho : ∀ i, i ∈ o) (P : System ι m) (s : ℕ)
    {w : ℕ} (hc : ∀ i, Short w (c i)) :
    (countedOracle P o s c).1 = oracle P o s c ∧
    (countedOracle P o s c).2 ≤ rowTests m (Fintype.card ι) o.length s w := by
  have hh := countedSelect_spec ho P (s+inputBits c) c
  exact ⟨hh.1,hh.2.trans (Nat.mul_le_mul_left _
    (lineCount_mono (Nat.add_le_add_left (inputBits_le hc) s) _ _ _))⟩

#print axioms countedOracle_spec
end KiwiLean.R412.Adaptive.ExactLP
