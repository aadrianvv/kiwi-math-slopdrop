import KiwiLean.R412.ShortenWalk

/-!
# R412: actual shortest paths with chosen variable labels

One Bellman table for a fixed target, with an explicit row for each
source. Every update uses just the previous table. The output is a
list of variables, so taking the minimum has retained a witness for
the separating cut. Ties need no genericity.
-/

set_option autoImplicit false

namespace KiwiLean.R412.Adaptive.Bellman

variable {V : Type*} {m : ℕ}

abbrev Table (V : Type*) (m : ℕ) := List (V × List (Fin m))

def pick (y : Point m) (q : List (Fin m)) : List (List (Fin m)) → List (Fin m)
  | [] => q
  | p :: l =>
    let r := pick y q l
    if cost y p ≤ cost y r then p else r

theorem pick_spec (y : Point m) (q : List (Fin m)) (l : List (List (Fin m))) :
    pick y q l ∈ q :: l ∧ ∀ p ∈ q :: l, cost y (pick y q l) ≤ cost y p := by
  induction l with
  | nil => simp [pick]
  | cons p l ih =>
    rw [pick]
    split
    · rename_i h
      refine ⟨by simp,fun r hr => ?_⟩
      rcases List.mem_cons.mp hr with rfl|hr
      · exact h.trans (ih.2 _ (by simp))
      rcases List.mem_cons.mp hr with rfl|hr
      · exact le_rfl
      · exact h.trans (ih.2 _ (by simp [hr]))
    · rename_i h
      have hh := ih.1
      simp only [List.mem_cons] at hh
      refine ⟨by simp only [List.mem_cons]; tauto,fun r hr => ?_⟩
      rcases List.mem_cons.mp hr with rfl|hr
      · exact ih.2 _ (by simp)
      rcases List.mem_cons.mp hr with rfl|hr
      · exact le_of_not_ge h
      · exact ih.2 _ (by simp [hr])

variable (links : V → V → List (Fin m)) (direct : V → V → Fin m)
  (y : Point m) (vertices : List V)

def options (u : V) (t : Table V m) :=
  t.flatMap fun zp => (links u zp.1).map fun i => i :: zp.2

theorem mem_options {q : List (Fin m)} {u : V} {t : Table V m} :
    q ∈ options links u t ↔ ∃ z p i, (z,p) ∈ t ∧ i ∈ links u z ∧ q = i :: p := by
  simp only [options,List.mem_flatMap,List.mem_map,Prod.exists]
  constructor
  · rintro ⟨z,p,hp,i,hi,rfl⟩
    exact ⟨z,p,i,hp,hi,rfl⟩
  · rintro ⟨z,p,i,hp,hi,rfl⟩
    exact ⟨z,p,hp,i,hi,rfl⟩

variable [DecidableEq V]

def line (u v : V) (t : Table V m) :=
  pick y (if u = v then [] else [direct u v]) (options links u t)

def table (v : V) : ℕ → Table V m
  | 0 => [(v,[])]
  | k+1 =>
    let t := table v k
    vertices.map (fun u => (u,line links direct y u v t))

variable [Fintype V]

def Sound (v : V) (k : ℕ) (t : Table V m) :=
  ∀ z p, (z,p) ∈ t → LabelWalk links Finset.univ z v p ∧ p.length ≤ k

def Optimal (v : V) (k : ℕ) (t : Table V m) :=
  ∀ z p, LabelWalk links Finset.univ z v p → p.length ≤ k →
    ∃ r, (z,r) ∈ t ∧ cost y r ≤ cost y p

variable {links direct y vertices} {k : ℕ} {u v : V} {t : Table V m}

theorem line_sound (hd : ∀ a b, direct a b ∈ links a b) (ht : Sound links v k t) :
    LabelWalk links Finset.univ u v (line links direct y u v t) ∧
      (line links direct y u v t).length ≤ k+1 := by
  unfold line
  generalize he : pick y (if u = v then [] else [direct u v]) (options links u t) = q
  have hh := (pick_spec y (if u = v then [] else [direct u v]) (options links u t)).1
  rw [he] at hh
  rcases List.mem_cons.mp hh with h|h
  · rw [h]
    split
    · subst v; exact ⟨.nil _,Nat.zero_le _⟩
    · exact ⟨.cons (Finset.mem_univ _) (hd _ _) (.nil _),Nat.succ_le_succ (Nat.zero_le _)⟩
  · obtain ⟨z,p,i,hp,hi,rfl⟩ := (mem_options links).mp h
    obtain ⟨hw,hl⟩ := ht z p hp
    exact ⟨.cons (Finset.mem_univ _) hi hw,Nat.succ_le_succ hl⟩

theorem line_optimal (ht : Optimal links y v k t)
    {p : List (Fin m)} (hp : LabelWalk links Finset.univ u v p) (hl : p.length ≤ k+1) :
    cost y (line links direct y u v t) ≤ cost y p := by
  cases hp with
  | nil =>
    apply (pick_spec _ _ _).2
    simp
  | @cons u z v i p _ hi hw =>
    obtain ⟨r,hr,hc⟩ := ht _ _ hw (Nat.le_of_succ_le_succ hl)
    refine ((pick_spec _ _ _).2 (i :: r) (List.mem_cons_of_mem _ ?_)).trans
      (add_le_add_right hc (y i))
    exact (mem_options links).mpr ⟨z,r,i,hr,hi,rfl⟩

theorem table_spec (hd : ∀ a b, direct a b ∈ links a b) (hv : ∀ a, a ∈ vertices)
    (y : Point m) (v : V) (k : ℕ) :
    Sound links v k (table links direct y vertices v k) ∧
      Optimal links y v k (table links direct y vertices v k) := by
  induction k with
  | zero =>
    constructor
    · intro z p h
      simp [table] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨.nil _,le_rfl⟩
    · intro z p h hh
      cases h with
      | nil => exact ⟨[],by simp [table],le_rfl⟩
      | cons => simp at hh
  | succ k ih =>
    constructor
    · intro z p h
      rw [table] at h
      obtain ⟨u,_,he⟩ := List.mem_map.mp h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact line_sound hd ih.1
    · intro z p h hh
      refine ⟨_,?_,line_optimal ih.2 (direct := direct) h hh⟩
      rw [table]
      exact List.mem_map.mpr ⟨z,hv z,rfl⟩

def shortest (links : V → V → List (Fin m)) (direct : V → V → Fin m)
    (y : Point m) (vertices : List V) (u v : V) :=
  line links direct y u v (table links direct y vertices v (Fintype.card V - 1))

theorem shortest_spec (hd : ∀ a b, direct a b ∈ links a b) (hv : ∀ a, a ∈ vertices)
    (hy : ∀ a b i, i ∈ links a b → 0 ≤ y i) (u v : V) :
    let q := shortest links direct y vertices u v
    LabelWalk links Finset.univ u v q ∧ q.length ≤ Fintype.card V ∧
    ∀ p, LabelWalk links Finset.univ u v p → cost y q ≤ cost y p := by
  obtain ⟨hs,ho⟩ := table_spec hd hv y v (Fintype.card V - 1)
  have he : Fintype.card V - 1 + 1 = Fintype.card V :=
    Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨u⟩)
  obtain ⟨hw,hl⟩ := line_sound hd hs (u := u) (y := y)
  refine ⟨hw,hl.trans he.le,fun p hp => ?_⟩
  obtain ⟨r,hr,hc,hcost⟩ := hp.shorten hy
  exact (line_optimal ho hr (by rw [he]; exact hc)).trans hcost

end KiwiLean.R412.Adaptive.Bellman
