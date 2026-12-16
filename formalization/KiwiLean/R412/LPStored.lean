import KiwiLean.R412.LPStrict

/-!
# R412: materialized row and perceptron updates

Use finite vectors for the coordinates and an association list for
the row table. This avoids evaluating a recursively composed chain
of old matrix updates at every dot product. The instrumented version
counts every tested row, including the final scan on each pass.
-/

set_option autoImplicit false
namespace KiwiLean.R412.Adaptive.Rescale

variable {ι : Type*} {m : ℕ}

def store (x : Point m) : Point m :=
  let v := Vector.ofFn x
  fun i => v[i.val]

lemma stored (x : Point m) : store x = x := by
  funext i
  simp [store]

variable [DecidableEq ι]

def cache (order : List ι) (a : ι → Point m) : ι → Point m :=
  let rows := order.map fun j => (j,store (a j))
  fun i => (rows.lookup i).getD 0

lemma cache_eq {o : List ι} (ho : ∀ i, i ∈ o) (a : ι → Point m) : cache o a = a := by
  have hh (i : ι) (l : List ι) (hi : i ∈ l) :
      (l.map fun j => (j,store (a j))).lookup i = some (a i) := by
    induction l with
    | nil => simp at hi
    | cons j l ih =>
      by_cases he : j = i
      · subst j
        simp [stored]
      have hij : (i == j) = false := by simp [Ne.symm he]
      simpa only [List.map_cons,List.lookup,hij] using ih ((List.mem_cons.mp hi).resolve_left (Ne.symm he))
  exact funext fun i => by simp only [cache,hh i o (ho i),Option.getD_some]

def countedBad (a : ι → Point m) (x : Point m) : List ι → Option ι × ℕ
  | [] => (none,0)
  | i::l =>
    if dot (a i) x ≤ 0 then (some i,1)
    else
      let p := countedBad a x l
      (p.1,p.2+1)

omit [DecidableEq ι] in
lemma countedBad_spec (a : ι → Point m) (x : Point m) (o : List ι) :
    (countedBad a x o).1 = bad a o x ∧ (countedBad a x o).2 ≤ o.length := by
  induction o with
  | nil => simp [bad,countedBad]
  | cons i l ih =>
    by_cases h : dot (a i) x ≤ 0
    · simp [bad,countedBad,h]
    simpa [bad,countedBad,h] using ih

def countedRun (a : ι → Point m) (o : List ι) : ℕ → (Point m × List ι) × ℕ
  | 0 => ((0,[]),0)
  | t+1 =>
    let p := countedRun a o t
    let r := countedBad a p.1.1 o
    let b := match r.1 with
      | none => p.1
      | some i => (store (a i + p.1.1),i::p.1.2)
    (b,p.2+r.2)

omit [DecidableEq ι] in
lemma countedRun_spec (a : ι → Point m) (o : List ι) (t : ℕ) :
    (countedRun a o t).1 = run a o t ∧ (countedRun a o t).2 ≤ t * o.length := by
  induction t with
  | zero => simp [countedRun,run]
  | succ t ih =>
    rw [countedRun,run]
    simp only [ih.1,(countedBad_spec a _ o).1,stored,Nat.succ_mul]
    exact ⟨rfl,Nat.add_le_add ih.2 (countedBad_spec a _ o).2⟩

#print axioms cache_eq
#print axioms countedRun_spec
end KiwiLean.R412.Adaptive.Rescale
