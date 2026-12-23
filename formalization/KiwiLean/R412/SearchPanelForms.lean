import KiwiLean.R412.RationalPanel

/-!
Every static field of a local arithmetic panel belongs to one fixed finite
stock. The stock contains no input vertices, labels, graph, coins or
distances; it is chosen before the input size is known. A source contributes
only its row-computed tag predicate when an entry is read. Every actual
panel in the bounds is recovered field-for-field, up to three explicit
bijections of the private finite alphabets. Recovery is an equality of
the entire Name structure, not merely a cardinal count.
-/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
namespace KiwiLean.R412.Perturbation.Exact.PanelForms
variable {X E : Type}

/-- Edge side, oriented endpoints and base, three Boolean flags, root,
leaf map, picked edge and pair. All fields are fixed-host symbols. -/
abbrev Form (E : Type) (n m k : ℕ) :=
  (Fin m → Fin n → Bool) × (Fin m → Fin n) × (Fin m → Fin n) ×
  (Fin m → E) × (Fin m → Bool) × (Fin m → Bool) × (Fin m → Bool) ×
  Fin n × (Fin k → Fin n) × Fin m × Fin k × Fin k

abbrev Stock (E : Type) (v e l : ℕ) := Σ n : Fin (v+1), Σ m : Fin (e+1),
  Σ k : Fin (l+1), Form E n.val m.val k.val

/-- An order of this constant finite book may be fixed once, for the host.
No order of the input vertices or enumeration of subsets of X occurs here. -/
noncomputable def book [Fintype E] (v e l : ℕ) : List (Stock E v e l) :=
  Finset.univ.toList

theorem in_book [Fintype E] {v e l : ℕ} (u : Stock E v e l) : u ∈ book v e l :=
  Finset.mem_toList.mpr (Finset.mem_univ _)

def pack (A : Name X E) {n m k : ℕ}
    (i : A.V ≃ Fin n) (j : A.F ≃ Fin m) (t : A.K ≃ Fin k) : Form E n m k :=
  ⟨fun f x => A.side (j.symm f) (i.symm x), fun f => i (A.u (j.symm f)),
   fun f => i (A.v (j.symm f)), fun f => A.base (j.symm f),
   fun f => A.reverse (j.symm f), fun f => A.back (j.symm f),
   fun f => A.front (j.symm f), i A.root, fun a => i (A.leaf (t.symm a)),
   j A.g,t A.a,t A.b⟩

/-- Read using arbitrary local labels; in the raw program take all three
bijections to be identity maps on Fin. -/
def read {V F K : Type} [Fintype F] [Fintype K] {n m k : ℕ}
    (i : V ≃ Fin n) (j : F ≃ Fin m) (t : K ≃ Fin k) (p : Form E n m k)
    (tag : X → Bool) : Name X E :=
  let ⟨side,u,v,base,reverse,back,front,o,leaf,g,a,b⟩ := p
  { V := V, F := F, K := K, side f x := side (j f) (i x),
    u f := i.symm (u (j f)), v f := i.symm (v (j f)), base f := base (j f),
    reverse f := reverse (j f), back f := back (j f), front f := front (j f),
    root := i.symm o, leaf a := i.symm (leaf (t a)), tag := tag,
    g := j.symm g, a := t.symm a, b := t.symm b }

theorem read_pack (A : Name X E) {n m k : ℕ}
    (i : A.V ≃ Fin n) (j : A.F ≃ Fin m) (t : A.K ≃ Fin k) :
    read i j t (pack A i j t) A.tag = A := by
  cases A
  simp [read,pack]

def Represented [Fintype E] (A : Name X E) (v e l : ℕ) : Prop :=
  ∃ (s : Stock E v e l), s ∈ book v e l ∧
    ∃ (i : A.V ≃ Fin s.1.val) (j : A.F ≃ Fin s.2.1.val) (t : A.K ≃ Fin s.2.2.1.val),
      read i j t s.2.2.2 A.tag = A

theorem covers [Fintype E] (A : Name X E) [Fintype A.V] {v e l : ℕ}
    (hv : Fintype.card A.V ≤ v) (he : Fintype.card A.F ≤ e) (hl : Fintype.card A.K ≤ l) :
    Represented A v e l := by
  let i := Fintype.equivFin A.V
  let j := Fintype.equivFin A.F
  let t := Fintype.equivFin A.K
  let s : Stock E v e l := ⟨⟨_,Nat.lt_succ_of_le hv⟩,⟨_,Nat.lt_succ_of_le he⟩,
    ⟨_,Nat.lt_succ_of_le hl⟩,pack A i j t⟩
  exact ⟨s,in_book s,i,j,t,read_pack A i j t⟩

#print axioms covers
end KiwiLean.R412.Perturbation.Exact.PanelForms
