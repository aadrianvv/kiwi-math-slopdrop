import KiwiLean.P25b.ForwardCuts

/-! R408 §6. A forward Ramseyan split for paths in a finite monoid.
The level at each node depends only on the prefix up to that node.
Thus paths in a tree receive compatible levels on their common trunk.
All intervals between equal levels in a neighbourhood multiply as a
left-zero semigroup. -/
noncomputable section
namespace KiwiLean.P25b.Forward
open scoped Classical
set_option autoImplicit false

variable {M : Type*} [Monoid M]

def Neighbours (f : ℕ → ℕ) (s e h : ℕ) (i : ℕ) :=
  s ≤ i ∧ i ≤ e ∧ f i = h

def Absorbs (p : Path M) (f : ℕ → ℕ) (s e : ℕ) : Prop :=
  ∀ h i j u v : ℕ, (∀ t, s ≤ t → t ≤ e → h ≤ f t) →
    Neighbours f s e h i → Neighbours f s e h j →
    Neighbours f s e h u → Neighbours f s e h v →
    i < j → u < v → p.seg i j * p.seg u v = p.seg i j

structure Split (M : Type*) [Monoid M] where
  bound : ℕ
  level : Path M → ℕ → ℕ
  bounded : ∀ p t, level p t < bound
  online : ∀ {p q t}, Agree p q t → level p t = level q t
  sound : ∀ p s e, Absorbs p (level p) s e

variable [Fintype M]

private def code (x : M) := (Fintype.equivFin M x).val

omit [Monoid M] in
private theorem code_lt (x : M) : code x < Fintype.card M :=
  (Fintype.equivFin M x).isLt

omit [Monoid M] in
private theorem code_inj : Function.Injective (code (M:=M)) :=
  fun _ _ h => (Fintype.equivFin M).injective (Fin.ext h)

private def stage (p : Path M) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | d+1, r, a, i =>
    if p.last r a i = i then code (p.seg a i)
    else Fintype.card M + stage p d (r+1) (p.last r a i) i

private theorem stage_bound (p : Path M) (d r a i : ℕ) :
    stage p d r a i ≤ d * Fintype.card M := by
  induction d generalizing r a with
  | zero => simp [stage]
  | succ d ih =>
    rw [stage,Nat.succ_mul]
    have := ih (r+1) (p.last r a i)
    have := code_lt (p.seg a i)
    split <;> omega

private theorem stage_history {p q : Path M} {i : ℕ} (ag : Agree p q i)
    (d r a : ℕ) (ai : a < i) : stage p d r a i = stage q d r a i := by
  induction d generalizing r a with
  | zero => rfl
  | succ d ih =>
    rw [stage,stage,p.last_agree r a ag,ag a i ai.le le_rfl]
    split
    · rfl
    rename_i h
    exact congrArg (Fintype.card M + ·) (ih _ _ (lt_of_le_of_ne (q.last_le r a ai.le) h))

private theorem stage_sound (p : Path M) (d r a s e : ℕ) (as' : a < s) (se : s ≤ e)
    (enough : Fintype.card M < r+d) (good : r ≤ rank (p.seg a e)) :
    Absorbs p (stage p d r a) s e := by
  induction d generalizing r a with
  | zero =>
    have := rank_le (p.seg a e)
    omega
  | succ d ih =>
    intro h i j u v minimum atI atJ atU atV ij uv
    by_cases small : h < Fintype.card M
    · have low {t} (w : Neighbours (stage p (d+1) r a) s e h t) :
          p.last r a t = t ∧ code (p.seg a t) = h := by
        have eq := w.2.2
        rw [stage] at eq
        split at eq
        · exact ⟨by assumption,eq⟩
        omega
      obtain ⟨ci,_⟩ := low atI
      obtain ⟨cj,cj'⟩ := low atJ
      have ai := as'.trans_le atI.1
      have eq : p.seg a j * p.seg u v = p.seg a j := by
        have ju := code_inj (cj'.trans (low atU).2.symm)
        have vj := code_inj ((low atV).2.trans cj'.symm)
        exact (congrArg (· * p.seg u v) ju).trans
          ((p.add (as'.le.trans atU.1) uv.le).trans vj)
      have price := p.cut_price r a ai ij ci cj
      have order : r ≤ rank (p.seg a j) := by
        rw [← p.add (as'.le.trans atJ.1) atJ.2.1] at good
        exact good.trans (rank_left ..)
      apply absorb (x:=p.seg a i)
      · rw [p.add ai.le ij.le]
        exact price.trans order
      rw [p.add ai.le ij.le]
      exact eq
    have off (t) (l : s ≤ t) (u : t ≤ e) : p.last r a t ≠ t := by
      intro c
      have high := minimum t l u
      rw [stage,ite_eq_left c] at high
      exact small (high.trans_lt (code_lt _))
    obtain ⟨lt,fix⟩ := p.no_cuts_between r a as' se off
    let b := p.last r a e
    let f := stage p d (r+1) b
    have shift (t) (l : s ≤ t) (u : t ≤ e) :
        stage p (d+1) r a t = Fintype.card M + f t := by
      rw [stage,ite_eq_right (off t l u),fix t l u]
    have move {t} (w : Neighbours (stage p (d+1) r a) s e h t) :
        Neighbours f s e (h - Fintype.card M) t := by
      have := shift t w.1 w.2.1
      exact ⟨w.1,w.2.1,by have := w.2.2; omega⟩
    have more := (p.no_cut r a (as'.trans_le se) (off e se le_rfl)).2
    exact ih (r+1) b lt (by omega) more _ _ _ _ _
      (fun t l u => by change h - Fintype.card M ≤ f t; have := minimum t l u; have := shift t l u; omega)
      (move atI) (move atJ) (move atU) (move atV) ij uv

/-- Prefix-compatible levels, including the root as a singleton class. -/
def split (M : Type*) [Monoid M] [Fintype M] : Split M where
  bound := (Fintype.card M + 1) * Fintype.card M + 2
  level p i := if i=0 then 0 else stage p (Fintype.card M+1) 0 0 i + 1
  bounded p t := by
    have := stage_bound p (Fintype.card M+1) 0 0 t
    split <;> omega
  online := by
    intro p q t ag
    split
    · rfl
    rw [stage_history ag _ _ _ (by omega)]
  sound := by
    intro p s e h i j u v minimum atI atJ atU atV ij uv
    let f := stage p (Fintype.card M+1) 0 0
    let g (t : ℕ) := if t=0 then 0 else f t + 1
    have hj : g j = h := atJ.2.2
    rw [show g j = f j + 1 from ite_eq_right (by omega)] at hj
    have nz : 0 < s := by
      by_contra! hs
      have step : h ≤ g 0 := minimum _ hs (Nat.zero_le _)
      simp [g] at step
      omega
    have move {t} (w : Neighbours g s e h t) : Neighbours f s e (h-1) t := by
      have a := w.1
      have b := w.2.2
      rw [show g t = f t + 1 from ite_eq_right (by omega)] at b
      exact ⟨a,w.2.1,by omega⟩
    apply stage_sound p (Fintype.card M+1) 0 0 s e nz (atI.1.trans atI.2.1)
      (by omega) (Nat.zero_le _) _ _ _ _ _ _ (move atI) (move atJ) (move atU) (move atV) ij uv
    intro t l upper
    have hh : h ≤ g t := minimum t l upper
    rw [show g t = f t + 1 from ite_eq_right (by omega)] at hh
    change h - 1 ≤ f t
    omega

#print axioms split
end KiwiLean.P25b.Forward
