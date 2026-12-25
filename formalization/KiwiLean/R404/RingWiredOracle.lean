import KiwiLean.R404.RingWiredNetwork

/-! # Exact finite oracle for all fills of a deterministic panel

With n connected painted pieces, two test banks and n exterior
shoulders supply a (n+2)-by-(n+2) ordinary connectivity matrix. An
explicit positive Boolean formula in that one matrix gives the answer
for every choice of open pieces. It works for a clipped piece split
into connected components, for overlapping banks, and for touching
pieces. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RimRead
open Set
open scoped Classical

def oracle {ι α : Type*} (rim : ι → α) (inc : α → ι → Prop) (read : α → α → Prop) :
    List ι → α → α → Prop
  | [], j, k => read j k
  | i :: is, j, k =>
    oracle rim inc read is j k ∨
      (inc j i ∨ oracle rim inc read is j (rim i)) ∧
      (inc k i ∨ oracle rim inc read is k (rim i))

theorem oracle_iff {ι α : Type*} (C : ι → Set Site) (B : α → Set Site)
    (label : ι → α) (W : Set Site)
    (con : ∀ i, ∀ x ∈ C i, ∀ y ∈ C i, Walk (C i) x y)
    (shoulder : ∀ i, B (label i) = shore (C i)) (chosen : List ι) :
    ∀ j k, across (filled C W chosen) (B j) (B k) ↔
      oracle label (fun j i => (B j ∩ C i).Nonempty)
        (fun j k => across W (B j) (B k)) chosen j k := by
  induction chosen with
  | nil => exact fun _ _ => Iff.rfl
  | cons i is ih =>
    intro j k
    simp only [filled,wired_with_contacts (con i),reaches,← shoulder i,ih,oracle]

abbrev Bank (n : ℕ) := Bool ⊕ Fin n

def bank {n : ℕ} (C : Fin n → Set Site) (P T : Set Site) : Bank n → Set Site
  | .inl false => P
  | .inl true => T
  | .inr i => shore (C i)

def exteriorBits {n : ℕ} (C : Fin n → Set Site) (W P T : Set Site) :
    (Bank n × Bank n) → Bool :=
  fun jk => decide (across W (bank C P T jk.1) (bank C P T jk.2))

def panelRead {n : ℕ} (C : Fin n → Set Site) (P T : Set Site) (chosen : List (Fin n))
    (bits : (Bank n × Bank n) → Bool) : Bool :=
  decide (oracle Sum.inr (fun j i => (bank C P T j ∩ C i).Nonempty)
    (fun j k => bits (j,k) = true) chosen (.inl false) (.inl true))

theorem panel_read_exact {n : ℕ} (C : Fin n → Set Site) (W P T : Set Site)
    (con : ∀ i, ∀ x ∈ C i, ∀ y ∈ C i, Walk (C i) x y) (chosen : List (Fin n)) :
    panelRead C P T chosen (exteriorBits C W P T) = true ↔ across (filled C W chosen) P T := by
  have E := (oracle_iff C (bank C P T) Sum.inr W con (fun _ => rfl) chosen
    (.inl false) (.inl true)).symm
  have l : bank C P T (Sum.inl false) = P := rfl
  have r : bank C P T (Sum.inl true) = T := rfl
  rw [l,r] at E
  simpa only [panelRead,exteriorBits,decide_eq_true_eq] using E

theorem panel_bit_count (n : ℕ) : Fintype.card (Bank n × Bank n) = (n+2)^2 := by
  simp [Bank,pow_two,add_comm]

#print axioms panel_read_exact
#print axioms panel_bit_count
end KiwiLean.R404.Triangular.RimRead
