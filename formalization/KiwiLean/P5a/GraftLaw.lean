module

public import KiwiLean.P5a.TreeLaw
public import KiwiLean.P5a.GraftBasic

/-! # Independent grafts preserve the Galton–Watson law -/

@[expose] public section
namespace KiwiLean.P5a.Forest

private theorem bind_eq_on_support {α β : Type*} {p : PMF α} {f g : α → PMF β}
    (h : ∀ x ∈ p.support, f x = g x) : p.bind f = p.bind g := by
  apply PMF.ext
  intro y
  rw [PMF.bind_apply, PMF.bind_apply]
  apply tsum_congr
  intro x
  by_cases hx : x ∈ p.support
  · rw [h x hx]
  · rw [PMF.mem_support_iff, not_not] at hx
    rw [hx, zero_mul, zero_mul]

/-- Interchange the two middle independent draws. -/
private theorem bind_pair_map {α β γ δ ε : Type*}
    (p : PMF α) (q : PMF β) (r : α → PMF γ) (s : β → PMF δ) (f : γ → δ → ε) :
    (p.bind fun x => q.bind fun y => (r x).bind fun z => (s y).map (f z)) =
      (p.bind r).bind fun z => (q.bind s).map (f z) := by
  rw [PMF.bind_bind]
  apply congrArg (PMF.bind p)
  funext x
  simp_rw [PMF.map_bind]
  exact PMF.bind_comm q (r x) (fun y z => (s y).map (f z))

/-- Extend the forest at depth a using one independent sample of law p
for every vertex reached at that depth. -/
noncomputable def graftLaw (a : ℕ) (p : PMF Tree) (f : List Tree) : PMF (List Tree) :=
  (forestLaw p (generation a f).length).map (graft a f)

theorem graftLaw_zero (p : PMF Tree) (f : List Tree) :
    graftLaw 0 p f = forestLaw p f.length := by
  rw [graftLaw, generation, show graft 0 f = id by funext g; rw [graft]; rfl, PMF.map_id]

theorem graftLaw_nil (a : ℕ) (p : PMF Tree) : graftLaw a p [] = PMF.pure [] := by
  cases a with
  | zero => rw [graftLaw_zero]; rfl
  | succ a => simp only [graftLaw, generation_nil, List.length_nil, forestLaw, PMF.pure_map, graft]

/-- Independent replacement samples split at any prescribed forest boundary. -/
theorem graftLaw_append (a : ℕ) (p : PMF Tree) (f g : List Tree) :
    graftLaw a p (f ++ g) =
      (graftLaw a p f).bind fun u => (graftLaw a p g).map (fun v => u ++ v) := by
  unfold graftLaw
  rw [generation_append, List.length_append, ← forestLaw_append, PMF.map_bind, PMF.bind_map]
  apply bind_eq_on_support
  intro u hu
  rw [Function.comp_apply, PMF.map_comp, PMF.map_comp]
  apply congrArg (fun F => (forestLaw p (generation a g).length).map F)
  funext v
  exact graft_append (forestLaw_length hu) g v

/-- For a single root, growing from depth a+1 is the same as growing
the forest of its children from depth a. -/
theorem graftLaw_singleton (a : ℕ) (p : PMF Tree) (cs : List Tree) :
    graftLaw (a + 1) p [.node cs] = (graftLaw a p cs).map (fun ds => [.node ds]) := by
  unfold graftLaw
  rw [generation_cons, generation_nil, List.append_nil, PMF.map_comp]
  unfold PMF.map
  apply bind_eq_on_support
  intro u hu
  have hl := forestLaw_length hu
  simp only [Function.comp_apply, graft, ← hl, List.take_length]

theorem graftLaw_cons (a : ℕ) (p : PMF Tree) (cs ts : List Tree) :
    graftLaw (a + 1) p (.node cs :: ts) = (graftLaw a p cs).bind fun ds =>
      (graftLaw (a + 1) p ts).map (List.cons (.node ds)) := by
  rw [← List.singleton_append, graftLaw_append, graftLaw_singleton, PMF.bind_map]
  rfl

/-- Growth in two stages gives the same forest law as uninterrupted growth.
The two inductions separate depth from the number of initial roots. -/
theorem forestLaw_bind_graftLaw (a b m : ℕ) :
    (forestLaw (treeLaw a) m).bind (graftLaw a (treeLaw b)) =
      forestLaw (treeLaw (a + b)) m := by
  induction a generalizing m with
  | zero =>
    rw [Nat.zero_add, ← PMF.bind_const (forestLaw (treeLaw 0) m) (forestLaw (treeLaw b) m)]
    apply bind_eq_on_support
    intro f hf
    rw [graftLaw_zero, forestLaw_length hf]
  | succ a ih =>
    rw [Nat.succ_add]
    induction m with
    | zero => rw [forestLaw_zero, PMF.pure_bind, graftLaw_nil, forestLaw_zero]
    | succ m ihm =>
      rw [forestLaw_succ, PMF.bind_bind, forestLaw_succ, treeLaw_succ a,
        treeLaw_succ (a + b), PMF.bind_bind, PMF.bind_bind]
      apply congrArg (PMF.bind geometric)
      funext n
      rw [PMF.bind_map, PMF.bind_map]
      simp only [Function.comp_def, PMF.bind_map, graftLaw_cons]
      rw [bind_pair_map (forestLaw (treeLaw a) n) _ (graftLaw a (treeLaw b))
        (graftLaw (a + 1) (treeLaw b)) (fun ds => List.cons (.node ds)), ih n,
        ← treeLaw_succ a, ← treeLaw_succ (a + b), ihm]

/-- The Galton–Watson graft identity with the random boundary size explicit. -/
theorem forestLaw_graft (a b m : ℕ) :
    ((forestLaw (treeLaw a) m).bind fun f =>
      (forestLaw (treeLaw b) (generation a f).length).map (graft a f)) =
      forestLaw (treeLaw (a + b)) m :=
  forestLaw_bind_graftLaw a b m

end KiwiLean.P5a.Forest
