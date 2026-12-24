import KiwiLean.P25b.StageBest
import KiwiLean.P25b.LongStrip

/-! R408 §6. At each level minimize the charge and then the size
among representations of one fixed labelled configuration up to
its residual group. A minimizer satisfies the next path bound. -/
namespace KiwiLean.P25b.Surgery.Picture
open Normalize Finset KiwiLean.R418 KiwiLean.P25a
set_option autoImplicit false

universe u
variable {α : Type u} [DecidableEq α] {P : Base α} {Q : Finset (Products P)}
  {N T k : ℕ} {ops : Finset (Branch (Colours P))}
  {t : Picture Q N} {A : State P} {V : Finset α} {d : α → α}

private theorem minimize {X : Type*} (p : X → Prop) (f g : X → ℕ) (ex : ∃ x, p x) :
    ∃ x, p x ∧ ∀ y, p y → ¬(f y < f x ∨ f y = f x ∧ g y < g x) := by
  classical
  obtain ⟨z,hz⟩ := ex
  have E : ∃ n, ∃ x, p x ∧ f x = n := ⟨_,z,hz,rfl⟩
  obtain ⟨a,ha,fa⟩ := Nat.find_spec E
  have F : ∃ n, ∃ x, p x ∧ f x = Nat.find E ∧ g x = n := ⟨_,a,ha,fa,rfl⟩
  obtain ⟨x,hx,fx,gx⟩ := Nat.find_spec F
  refine ⟨x,hx,?_⟩
  intro y hy better
  rcases better with lt|⟨eq,lt⟩
  · exact (not_lt_of_ge (Nat.find_min' E ⟨y,hy,rfl⟩)) (fx ▸ lt : f y < Nat.find E)
  exact (not_lt_of_ge (Nat.find_min' F ⟨y,hy,eq.trans fx,rfl⟩)) (gx ▸ lt : g y < Nat.find F)

private theorem start (T : ℕ) (v : Live ops t) :
    ∃ u : Picture Q N, Live ops u ∧ u.top = t.top ∧ u.raw = t.raw ∧
      ∀ w, Under 0 w → Every (Safe T 0) u false w := by
  have ok (j : ℕ) (w : List Event) (h : Under 0 w) : Safe T 0 (visit j false w) :=
    ⟨Limited.zero _ _,(Cheaper.high (Nat.zero_le j) w).2 h⟩
  induction v with
  | @tip a c z => exact ⟨.tip a c z,.tip,rfl,rfl,ok _⟩
  | @pass a L t empty step _ ih =>
    obtain ⟨u,v,e,f,good⟩ := ih
    exact ⟨.pass a L u,.pass empty (by rwa [e]) v,rfl,by rw [raw,raw,f],
      fun w h => ⟨ok _ _ h,good _ (ok _ _ h).2⟩⟩
  | @gate a L t empty same step _ ih =>
    obtain ⟨u,v,e,f,good⟩ := ih
    exact ⟨.pass a L (.pass a L u),.pass empty step (.pass empty (by rwa [e,← same]) v),
      rfl,by simp only [raw,f],
      fun w h => ⟨ok _ _ h,ok _ _ (ok _ _ h).2,good _ (ok _ _ (ok _ _ h).2).2⟩⟩
  | @fork a op l r mem left right _ _ il ir =>
    obtain ⟨u,v,e,f,good⟩ := il
    obtain ⟨z,p,q,s,wf⟩ := ir
    exact ⟨.fork a op u z,.fork mem (by rwa [e]) (by rwa [q]) v p,rfl,
      by simp only [raw,f,s],fun w h => ⟨ok _ _ h,good _ (ok _ _ h).2,wf _ (ok _ _ h).2⟩⟩

private def Candidate (ops : Finset (Branch (Colours P))) (A : State P) (V : Finset α)
    (d : α → α) (T k : ℕ) (x : Picture Q N) :=
  Live ops x ∧ Every (Safe T k) x false [] ∧ ∃ g ∈ A.H, Faithful x.raw A V (g ∘ d)

private theorem choose_best (ex : ∃ x : Picture Q N, Candidate ops A V d T k x) :
    ∃ x : Picture Q N, Candidate ops A V d T k x ∧
      Best ops T k (V.card + 1) V.card x false [] := by
  obtain ⟨x,hx,small⟩ := minimize _ (fun x => mass (V.card+1) x V.card) size ex
  obtain ⟨g,hg,ok⟩ := hx.2.2
  refine ⟨x,hx,hx.1,hx.2.1,(hx.1.tips_card ok.1).le,Nat.lt_succ_self _,A,V,_,ok,?_⟩
  intro y _ live safe h hh new
  exact small y ⟨live,safe,h*g,A.H.mul_mem hh hg,new⟩

theorem cap [Countable α] [Infinite α] (laws : TupleLaws P.G)
    (o : ∀ n, Finite (TupleOrbits P.G α n)) (v : Live ops t) (f : Faithful t.raw A V d) :
    ∃ y : Picture Q N, Live ops y ∧ Capped (3 * threshold Q N + 5) y ∧
      ∃ g ∈ A.H, Faithful y.raw A V (g ∘ d) := by
  let T := 3 * threshold Q N + 5
  have stage (k : ℕ) (hk : k ≤ N) : ∃ x : Picture Q N, Candidate ops A V d T k x := by
    induction k with
    | zero =>
      obtain ⟨u,val,_,eq,safe⟩ := start T v
      refine ⟨u,val,safe [] (by simp [Under]),1,A.H.one_mem,?_⟩
      rw [eq]
      exact f
    | succ k ih =>
      obtain ⟨x,hx,best⟩ := choose_best (ih (by omega))
      have tr := Best.all (fun z => ¬Eligible k z) (fun h => h.no_copy laws o) best
      have rd := Best.all (fun z => ¬Reducible z) (fun h => h.no_reduce) best
      have stop := long_strip hk best.live (best.safe.gates best.live) tr rd
      exact ⟨x,hx.1,(best.safe.both stop).mono (fun _ z => z.1.advance z.2),hx.2.2⟩
  obtain ⟨x,vx,safe,ok⟩ := stage N le_rfl
  exact ⟨x,vx,safe.mono (fun _ h => h.1),ok⟩

#print axioms cap
end KiwiLean.P25b.Surgery.Picture
