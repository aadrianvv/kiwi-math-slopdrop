import KiwiLean.P25b.ReadPicture

/-! R408 §§1 and 7. A WQO of finite subsets equipped with arbitrary
labels on their own domains. Uniform bounds on the displayed trees
give a single comparison witnessed by an actual automorphism. -/

namespace KiwiLean.P25b
open Finset KiwiLean.R418 KiwiLean.P25a Normalize Decode Surgery
open FirstOrder FirstOrder.Language
set_option autoImplicit false

universe u v
variable {α : Type u} {X : Type v} {r : X → X → Prop}

/-- A labelling is only required on the finite set. This also permits
the empty label type. -/
abbrev Labelled (α : Type u) (X : Type v) := Σ V : Finset α, ↥V → X

def Labelled.Embeds (G : GroupOn α) (r : X → X → Prop) (s t : Labelled α X) :=
  ∃ g ∈ G, ∀ x : s.1, ∃ h : g x ∈ t.1, r (s.2 x) (t.2 ⟨g x,h⟩)

instance {G : GroupOn α} [IsPreorder X r] : IsPreorder (Labelled α X) (Labelled.Embeds G r) where
  refl s := ⟨1,G.one_mem,fun x => ⟨x.property,refl_of r (s.2 x)⟩⟩
  trans := by
    rintro a b c ⟨p,hp,u⟩ ⟨q,hq,v⟩
    refine ⟨q*p,G.mul_mem hq hp,?_⟩
    intro x
    obtain ⟨m,l⟩ := u x
    obtain ⟨n,k⟩ := v ⟨p x,m⟩
    exact ⟨n,trans_of r l k⟩

private theorem from_moves {G : GroupOn α} {s t : Labelled α X}
    {l k : α → X} {g h : Equiv.Perm α} (hg : g ∈ G) (hh : h ∈ G)
    (sl : ∀ x : s.1, l x = s.2 x) (tk : ∀ y : t.1, k y = t.2 y)
    (m : ∃ p ∈ G, ∀ u ∈ s.1, ∃ z ∈ t.1, p (g u) = h z ∧ r (l u) (k z)) :
    Labelled.Embeds G r s t := by
  obtain ⟨p,hp,move⟩ := m
  refine ⟨h⁻¹*(p*g),G.mul_mem (G.inv_mem hh) (G.mul_mem hp hg),?_⟩
  intro x
  obtain ⟨z,hz,eq,le⟩ := move x x.property
  have pos : (h⁻¹*(p*g)) (x : α) = z := h.symm_apply_eq.mpr eq
  subst z
  exact ⟨hz,by rw [← sl x,← tk ⟨_,hz⟩]; exact le⟩

variable [DecidableEq α] [Countable α] [IsPreorder X r]

omit [Countable α] in
theorem labelled_of_diagrams {P : Base α} {N D : ℕ} {K : Type*} [Finite K]
    (B : Alphabet K (Colours P)) (h : WellQuasiOrdered r)
    (build : ∀ V : Finset α, V.Nonempty → ∀ l : α → X,
      ∃ (x : Diagram N D K X) (t : Display P) (A : State P) (g : Equiv.Perm α),
        g ∈ P.G ∧ Render t A V g ∧ Proper B x ∧ (tag x).head = false ∧
        (tag x).depth.val = 0 ∧ Semantics B l x t) :
    WellQuasiOrdered (Labelled.Embeds P.G r) := by
  intro f
  by_cases e : ∃ i, (f i).1 = ∅
  · obtain ⟨i,hi⟩ := e
    refine ⟨i,i+1,by omega,1,P.G.one_mem,?_⟩
    intro x
    exact False.elim ((Finset.nonempty_iff_ne_empty.mp ⟨x.val,x.property⟩) hi)
  push Not at e
  have pos (i : ℕ) := e i
  choose z hz using pos
  let l (i : ℕ) (u : α) := if hu : u ∈ (f i).1 then (f i).2 ⟨u,hu⟩ else (f i).2 ⟨z i,hz i⟩
  have lab (i : ℕ) (u : (f i).1) : l i u = (f i).2 u := by simp [l,u.property]
  choose x t A g hg ren ok head depth sem using fun i => build _ (e i) (l i)
  obtain ⟨i,j,lt,read⟩ := select_pair h x ok head depth
  obtain ⟨w,n,c,rd,sl⟩ := (sem i (ren i)).1
  obtain ⟨v,rel,r'⟩ := read rd
  exact ⟨i,j,lt,from_moves (hg i) (hg j) (lab i) (lab j)
    (sl.match_labels ((sem j (ren j)).2 r') rel)⟩

theorem labelled_of_capped [Infinite α] {L : Language}
    [L.Structure α] [Countable L.Symbols]
    (finish : ∀ (P : Base α), TupleLaws P.G → (∀ n, Finite (TupleOrbits P.G α n)) →
      ∀ (ops : Finset (Branch (Colours P))) (Q : Finset (Products P)) (N : ℕ),
      ∃ T, ∀ (t : Picture Q N) (A : State P) (V : Finset α) (d : α → α),
        t.Live ops → Faithful t.raw A V d →
        ∃ t' : Picture Q N, t'.Live ops ∧ t'.Capped T ∧
          ∃ g ∈ A.H, Faithful t'.raw A V (g ∘ d))
    (o : ∀ n : ℕ, Finite (TupleOrbits (automorphisms L α) α n))
    (h : MonadicallyNIP L α) (wqo : WellQuasiOrdered r) :
    WellQuasiOrdered (Labelled.Embeds (automorphisms L α) r) := by
  obtain ⟨P,eq,laws,ops,Q,F,build⟩ := monadic_initial o h
  obtain ⟨T,cap⟩ := finish P laws (by rwa [eq]) ops Q F.bound
  rw [← eq]
  apply labelled_of_diagrams (N := F.bound) (D := bound T F.bound + 1) (book ops Q) wqo
  intro V ne l
  obtain ⟨t,A,p,hp,faith,start⟩ := build V
  obtain ⟨a,ink⟩ := initial_ink start
  obtain ⟨s,_,rfl,live⟩ := ink.live (by rwa [faith.1.labels])
  obtain ⟨y,vy,hy,g,hg,fy⟩ := cap s A V p live faith
  obtain ⟨x,proper,head,depth,read⟩ := vy.diagram l hy
  exact ⟨x,y.raw,A,g*p,P.G.mul_mem (residual_le (P.cl.fix _) hg).1 hp,
    fy.1,proper,head,depth,read⟩

#print axioms labelled_of_diagrams
#print axioms labelled_of_capped
end KiwiLean.P25b
