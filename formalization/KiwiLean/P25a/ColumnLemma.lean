import KiwiLean.P25a.ColumnTests

/-! R407, PATCHES §5. Compare data columns directly on a central
interval. The first column agrees with an original carrier only on
the finite frame. Every exterior point for which the retained frame
is unexceptional must preserve the central data sequence. -/

namespace KiwiLean.P25a
open Finset KiwiLean.R418
set_option autoImplicit false

variable {α : Type*} {G : GroupOn α} {I : ℚ ↪ α} {w k : ℕ}
    {V : ℚ → Fin (w+1) → α}

theorem Tagged.column (h : Tagged G V k) (v : TI G V ∅)
    (seq : Carrier G I) (laws : TupleLaws G)
    {D : Finset α} {E : Finset ℚ} (ind : OrbitIndiscernibleOn G I (↑E : Set ℚ)ᶜ D)
    (d : ℚ ↪o ℚ) (p q : Fin k ↪o ℚ) (a b : ℚ)
    (lo : ∀ i t, p i < d t) (hi : ∀ i t, d t < q i)
    (left : ∀ i, a < p i) (right : ∀ i, q i < b)
    (ad : ∀ t, a < d t) (db : ∀ t, d t < b)
    (pa : ∀ i, p i ∉ E ∧ marker V (p i) = I (p i))
    (qa : ∀ i, q i ∉ E ∧ marker V (q i) = I (q i))
    (aa : a ∉ E ∧ marker V a = I a) (bb : b ∉ E ∧ marker V b = I b) :
    TI G (data V ∘ d) D := by
  classical
  have base := tuple_restrict (data_ind v) d
  apply laws.trivial base
  intro y hy
  by_contra bad
  have good : OrbitIndiscernibleOn G I (↑E : Set ℚ)ᶜ {y} :=
    fun n p q hp hq => (ind n p q hp hq).mono (singleton_subset_iff.mpr hy)
  obtain ⟨r,s,rin,sin,rs⟩ := two_bands E
  have sep (i j) := (lo i 0).trans (hi j 0)
  obtain ⟨u,uy,ub,up,uq⟩ := transport_band good p q b sep
    (fun i => (pa i).1) (fun i => (qa i).1) bb.1 r (s 0) rin (sin 0)
    (Or.inr ⟨fun i => ⟨(sep i i).trans (right i),right i⟩,fun i => rs i 0⟩)
  obtain ⟨z,zy,za,zp,zq⟩ := transport_band good p q a sep
    (fun i => (pa i).1) (fun i => (qa i).1) aa.1 s (r 0) sin (rin 0)
    (Or.inl ⟨fun i => ⟨left i,(left i).trans (sep i i)⟩,fun j => rs 0 j⟩)
  have ul := tuple_shift base u
  have zr := tuple_shift base z
  apply laws.cross (single_iff.mpr (seq.subrow r).1) (single_iff.mpr (seq.subrow s).1)
    ul zr _ _ _ _ 0 0 _ _ (tuple_unmove u uy bad) (tuple_unmove z zy bad)
  · exact fun t _ => single_iff.mpr (over_one seq (d := r) (t := s t) (Or.inl (fun i => rs i t)))
  · exact fun t _ => single_iff.mpr (over_one seq (d := s) (t := r t) (Or.inr (fun j => rs t j)))
  · exact fun t => h.transport_break (I := I) p q (d t) (fun i => lo i t)
      (fun i => hi i t) u r (fun i => (congrArg u.val (pa i).2).trans (up i))
      (fun i => (congrArg u.val (qa i).2).trans (uq i))
  · exact fun t => h.transport_break (I := I) p q (d t) (fun i => lo i t)
      (fun i => hi i t) z s (fun i => (congrArg z.val (pa i).2).trans (zp i))
      (fun i => (congrArg z.val (qa i).2).trans (zq i))
  · have eq : u.val (V b 0) = I (s 0) := (congrArg u.val bb.2).trans ub
    exact tuple_move (data_ind (tuple_gap v d b 0 (Or.inl db))) u eq (fun _ _ => rfl)
  · have eq : z.val (V a 0) = I (r 0) := (congrArg z.val aa.2).trans za
    exact tuple_move (data_ind (tuple_gap v d a 0 (Or.inr ad))) z eq (fun _ _ => rfl)

#print axioms Tagged.column
end KiwiLean.P25a
