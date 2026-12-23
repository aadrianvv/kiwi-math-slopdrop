import KiwiLean.S0696.TriangleCounts

@[expose] public section

namespace KiwiLean.S0696

open Finset

noncomputable section

variable {D : ℕ}

def prev {d : ℕ} (i : Fin d) : Fin d :=
  if i.val = 0 then ⟨d - 1, by have := i.isLt; omega⟩
  else ⟨i.val - 1, by have := i.isLt; omega⟩

lemma next_prev {d : ℕ} (hd : 3 ≤ d) (i : Fin d) : next (prev i) = i := by
  by_cases hi : i.val = 0
  · rw [prev, ite_eq_left hi]
    have hnot : ¬d - 1 + 1 < d := by have := i.isLt; omega
    rw [next_eq_zero_of_not_lt hnot]
    apply Fin.ext
    exact hi.symm
  · rw [prev, ite_eq_right hi]
    have hlt : i.val - 1 + 1 < d := by have := i.isLt; omega
    rw [next_eq_of_lt hlt]
    apply Fin.ext
    simp
    omega

lemma prev_next {d : ℕ} (hd : 3 ≤ d) (i : Fin d) : prev (next i) = i := by
  by_cases hi : i.val + 1 < d
  · rw [next_eq_of_lt hi]
    have hne : ¬i.val + 1 = 0 := by omega
    rw [prev, ite_eq_right hne]
    apply Fin.ext
    simp
  · rw [next_eq_zero_of_not_lt hi]
    rw [prev, ite_eq_left rfl]
    apply Fin.ext
    change d - 1 = i.val
    have := i.isLt
    omega

def triangleSign (t : ValidOrderedTriangle D) : Bool :=
  if t.1.i = next t.1.j then true else false

def Incident (t : ValidOrderedTriangle D) (u v : Vertex D (2 * D + 1)) : Prop :=
  u ∈ orderedTriangleFinset t.1 ∧ v ∈ orderedTriangleFinset t.1

def OrientedEdge (t : ValidOrderedTriangle D) (u v : Vertex D (2 * D + 1)) : Prop :=
  if triangleSign t then
    (u = t.1.a ∧ v = t.1.d) ∨ (u = t.1.d ∧ v = t.1.b) ∨ (u = t.1.b ∧ v = t.1.a)
  else
    (u = t.1.a ∧ v = t.1.b) ∨ (u = t.1.b ∧ v = t.1.d) ∨ (u = t.1.d ∧ v = t.1.a)

lemma eq_orderedTriangle_a_of_mem {t : OrderedTriangle D} {v : Vertex D (2 * D + 1)}
    (hv : v ∈ orderedTriangleFinset t) (htag : v.tag = .A) : v = t.a := by
  classical
  simp only [orderedTriangleFinset, mem_insert, mem_singleton] at hv
  rcases hv with h | h | h
  · exact h
  · have ht := congrArg Vertex.tag h
    rw [htag, orderedTriangle_b_tag] at ht
    cases ht
  · have ht := congrArg Vertex.tag h
    rw [htag, orderedTriangle_d_tag] at ht
    cases ht

lemma eq_orderedTriangle_b_of_mem {t : OrderedTriangle D} {v : Vertex D (2 * D + 1)}
    (hv : v ∈ orderedTriangleFinset t) (htag : v.tag = .B) : v = t.b := by
  classical
  simp only [orderedTriangleFinset, mem_insert, mem_singleton] at hv
  rcases hv with h | h | h
  · have ht := congrArg Vertex.tag h
    rw [htag, orderedTriangle_a_tag] at ht
    cases ht
  · exact h
  · have ht := congrArg Vertex.tag h
    rw [htag, orderedTriangle_d_tag] at ht
    cases ht

lemma eq_orderedTriangle_d_of_mem {t : OrderedTriangle D} {v : Vertex D (2 * D + 1)}
    (hv : v ∈ orderedTriangleFinset t) (htag : v.tag = .D) : v = t.d := by
  classical
  simp only [orderedTriangleFinset, mem_insert, mem_singleton] at hv
  rcases hv with h | h | h
  · have ht := congrArg Vertex.tag h
    rw [htag, orderedTriangle_a_tag] at ht
    cases ht
  · have ht := congrArg Vertex.tag h
    rw [htag, orderedTriangle_b_tag] at ht
    cases ht
  · exact h

lemma triangleSign_false_iff (t : ValidOrderedTriangle D) (hD : 3 ≤ D) :
    triangleSign t = false ↔ t.1.i = t.1.j := by
  have hn : next t.1.j ≠ t.1.j :=
    next_ne_self (three_le_length_deletedGrayVectors D hD) t.1.j
  by_cases h : t.1.i = next t.1.j
  · simp [triangleSign, h]
    exact hn
  · have hij : t.1.i = t.1.j := t.2.resolve_right h
    simp [triangleSign, hij]
    exact hn.symm

lemma triangleSign_true_iff (t : ValidOrderedTriangle D) :
    triangleSign t = true ↔ t.1.i = next t.1.j := by
  by_cases h : t.1.i = next t.1.j <;> simp [triangleSign, h]

def forwardTriangle (D : ℕ) (x : Fin D → ZMod (2 * D + 1)) (hx : coordSum x = 0)
    (j : Fin (deletedGrayVectors D).length) : ValidOrderedTriangle D :=
  ⟨⟨x, hx, j, j⟩, Or.inl rfl⟩

def backwardTriangle (D : ℕ) (x : Fin D → ZMod (2 * D + 1)) (hx : coordSum x = 0)
    (j : Fin (deletedGrayVectors D).length) : ValidOrderedTriangle D :=
  ⟨⟨x, hx, next j, j⟩, Or.inr rfl⟩

@[simp] lemma forwardTriangle_a_tag (D : ℕ) (x : Fin D → ZMod (2 * D + 1))
    (hx : coordSum x = 0) (j : Fin (deletedGrayVectors D).length) :
    ((forwardTriangle D x hx j).1.a).tag = .A := rfl

@[simp] lemma forwardTriangle_b_tag (D : ℕ) (x : Fin D → ZMod (2 * D + 1))
    (hx : coordSum x = 0) (j : Fin (deletedGrayVectors D).length) :
    ((forwardTriangle D x hx j).1.b).tag = .B := rfl

@[simp] lemma forwardTriangle_d_tag (D : ℕ) (x : Fin D → ZMod (2 * D + 1))
    (hx : coordSum x = 0) (j : Fin (deletedGrayVectors D).length) :
    ((forwardTriangle D x hx j).1.d).tag = .D := rfl

lemma forward_ne_backward (D : ℕ) (x : Fin D → ZMod (2 * D + 1)) (hx : coordSum x = 0)
    (j : Fin (deletedGrayVectors D).length) (hD : 3 ≤ D) :
    backwardTriangle D x hx j ≠ forwardTriangle D x hx j := by
  intro h
  have hi := congrArg (fun t : ValidOrderedTriangle D ↦ t.1.i) h
  have hn : next j ≠ j := next_ne_self (three_le_length_deletedGrayVectors D hD) j
  apply hn
  exact hi

lemma mem_orderedTriangle_a (t : OrderedTriangle D) : t.a ∈ orderedTriangleFinset t := by
  classical
  simp [orderedTriangleFinset]

lemma mem_orderedTriangle_b (t : OrderedTriangle D) : t.b ∈ orderedTriangleFinset t := by
  classical
  simp [orderedTriangleFinset]

lemma mem_orderedTriangle_d (t : OrderedTriangle D) : t.d ∈ orderedTriangleFinset t := by
  classical
  simp [orderedTriangleFinset]

lemma backwardTriangle_a_eq (D : ℕ) (x : Fin D → ZMod (2 * D + 1))
    (hx : coordSum x = 0) (j : Fin (deletedGrayVectors D).length) :
    (backwardTriangle D x hx j).1.a = (forwardTriangle D x hx j).1.a := rfl

lemma backwardTriangle_d_eq (D : ℕ) (x : Fin D → ZMod (2 * D + 1))
    (hx : coordSum x = 0) (j : Fin (deletedGrayVectors D).length) :
    (backwardTriangle D x hx j).1.d = (forwardTriangle D x hx j).1.d := rfl

lemma orientedEdge_of_sign_true (t : ValidOrderedTriangle D) (h : triangleSign t = true) :
    OrientedEdge t t.1.a t.1.d := by
  simp [OrientedEdge, h]

lemma orientedEdge_of_sign_false (t : ValidOrderedTriangle D) (h : triangleSign t = false) :
    OrientedEdge t t.1.d t.1.a := by
  simp [OrientedEdge, h]

lemma orientedEdge_true_b_a (t : ValidOrderedTriangle D) (h : triangleSign t = true) :
    OrientedEdge t t.1.b t.1.a := by
  simp [OrientedEdge, h]

lemma orientedEdge_false_a_b (t : ValidOrderedTriangle D) (h : triangleSign t = false) :
    OrientedEdge t t.1.a t.1.b := by
  simp [OrientedEdge, h]

lemma orientedEdge_true_d_b (t : ValidOrderedTriangle D) (h : triangleSign t = true) :
    OrientedEdge t t.1.d t.1.b := by
  simp [OrientedEdge, h]

lemma orientedEdge_false_b_d (t : ValidOrderedTriangle D) (h : triangleSign t = false) :
    OrientedEdge t t.1.b t.1.d := by
  simp [OrientedEdge, h]

lemma ad_edge_orientation_root (D : ℕ) (x : Fin D → ZMod (2 * D + 1))
    (hx : coordSum x = 0) (j : Fin (deletedGrayVectors D).length) (hD : 3 ≤ D) :
    ∃ t s : ValidOrderedTriangle D,
      t ≠ s ∧
      Incident t (forwardTriangle D x hx j).1.a (forwardTriangle D x hx j).1.d ∧
      Incident s (forwardTriangle D x hx j).1.a (forwardTriangle D x hx j).1.d ∧
      OrientedEdge t (forwardTriangle D x hx j).1.a (forwardTriangle D x hx j).1.d ∧
      OrientedEdge s (forwardTriangle D x hx j).1.d (forwardTriangle D x hx j).1.a ∧
      ∀ r : ValidOrderedTriangle D,
        Incident r (forwardTriangle D x hx j).1.a (forwardTriangle D x hx j).1.d →
          r = t ∨ r = s := by
  let t := backwardTriangle D x hx j
  let s := forwardTriangle D x hx j
  have hts : t ≠ s := forward_ne_backward D x hx j hD
  refine ⟨t, s, hts, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← backwardTriangle_a_eq D x hx j, ← backwardTriangle_d_eq D x hx j]
    exact ⟨mem_orderedTriangle_a t.1, mem_orderedTriangle_d t.1⟩
  · exact ⟨mem_orderedTriangle_a s.1, mem_orderedTriangle_d s.1⟩
  · rw [← backwardTriangle_a_eq D x hx j, ← backwardTriangle_d_eq D x hx j]
    exact orientedEdge_of_sign_true t ((triangleSign_true_iff t).mpr rfl)
  · exact orientedEdge_of_sign_false s ((triangleSign_false_iff s hD).mpr rfl)
  · intro r hr
    have har := eq_orderedTriangle_a_of_mem hr.1 (forwardTriangle_a_tag D x hx j)
    have hdr := eq_orderedTriangle_d_of_mem hr.2 (forwardTriangle_d_tag D x hx j)
    have hxr : x = r.1.x := congrArg Vertex.coord har
    have hc := congrArg Vertex.coord hdr
    change x + modVec (2 * D + 1) (cycleSum (deletedGrayVectors D) j) =
      r.1.x + modVec (2 * D + 1) (cycleSum (deletedGrayVectors D) r.1.j) at hc
    rw [hxr] at hc
    have hj : j = r.1.j := modCycleSum_injective D hD (add_left_cancel hc)
    rcases r.2 with hi | hi
    · right
      apply Subtype.ext
      apply orderedTriangle_ext
      · change r.1.x = x
        exact hxr.symm
      · change r.1.i = j
        exact hi.trans hj.symm
      · change r.1.j = j
        exact hj.symm
    · left
      apply Subtype.ext
      apply orderedTriangle_ext
      · change r.1.x = x
        exact hxr.symm
      · change r.1.i = next j
        exact hi.trans (congrArg next hj.symm)
      · change r.1.j = j
        exact hj.symm

lemma backwardPrev_a_eq (D : ℕ) (x : Fin D → ZMod (2 * D + 1)) (hx : coordSum x = 0)
    (i : Fin (deletedGrayVectors D).length) :
    (backwardTriangle D x hx (prev i)).1.a = (forwardTriangle D x hx i).1.a := rfl

lemma backwardPrev_b_eq (D : ℕ) (x : Fin D → ZMod (2 * D + 1)) (hx : coordSum x = 0)
    (i : Fin (deletedGrayVectors D).length) (hD : 3 ≤ D) :
    (backwardTriangle D x hx (prev i)).1.b = (forwardTriangle D x hx i).1.b := by
  rw [Vertex.mk.injEq]
  refine ⟨rfl, ?_⟩
  change x + modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) (next (prev i))) =
    x + modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) i)
  rw [next_prev (three_le_length_deletedGrayVectors D hD) i]

lemma backwardPrev_ne_forward (D : ℕ) (x : Fin D → ZMod (2 * D + 1))
    (hx : coordSum x = 0) (i : Fin (deletedGrayVectors D).length) (hD : 3 ≤ D) :
    backwardTriangle D x hx (prev i) ≠ forwardTriangle D x hx i := by
  intro h
  have hj := congrArg (fun t : ValidOrderedTriangle D ↦ t.1.j) h
  have hn := next_ne_self (three_le_length_deletedGrayVectors D hD) i
  apply hn
  calc
    next i = next (prev i) := congrArg next hj.symm
    _ = i := next_prev (three_le_length_deletedGrayVectors D hD) i

lemma ab_edge_orientation_root (D : ℕ) (x : Fin D → ZMod (2 * D + 1))
    (hx : coordSum x = 0) (i : Fin (deletedGrayVectors D).length) (hD : 3 ≤ D) :
    ∃ t s : ValidOrderedTriangle D,
      t ≠ s ∧
      Incident t (forwardTriangle D x hx i).1.a (forwardTriangle D x hx i).1.b ∧
      Incident s (forwardTriangle D x hx i).1.a (forwardTriangle D x hx i).1.b ∧
      OrientedEdge t (forwardTriangle D x hx i).1.a (forwardTriangle D x hx i).1.b ∧
      OrientedEdge s (forwardTriangle D x hx i).1.b (forwardTriangle D x hx i).1.a ∧
      ∀ r : ValidOrderedTriangle D,
        Incident r (forwardTriangle D x hx i).1.a (forwardTriangle D x hx i).1.b →
          r = t ∨ r = s := by
  let t := forwardTriangle D x hx i
  let s := backwardTriangle D x hx (prev i)
  have hts : t ≠ s := (backwardPrev_ne_forward D x hx i hD).symm
  refine ⟨t, s, hts, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨mem_orderedTriangle_a t.1, mem_orderedTriangle_b t.1⟩
  · rw [← backwardPrev_a_eq D x hx i, ← backwardPrev_b_eq D x hx i hD]
    exact ⟨mem_orderedTriangle_a s.1, mem_orderedTriangle_b s.1⟩
  · exact orientedEdge_false_a_b t ((triangleSign_false_iff t hD).mpr rfl)
  · rw [← backwardPrev_a_eq D x hx i, ← backwardPrev_b_eq D x hx i hD]
    exact orientedEdge_true_b_a s ((triangleSign_true_iff s).mpr rfl)
  · intro r hr
    have har := eq_orderedTriangle_a_of_mem hr.1 (forwardTriangle_a_tag D x hx i)
    have hbr := eq_orderedTriangle_b_of_mem hr.2 (forwardTriangle_b_tag D x hx i)
    have hxr : x = r.1.x := congrArg Vertex.coord har
    have hc := congrArg Vertex.coord hbr
    change x + modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) i) =
      r.1.x + modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) r.1.i) at hc
    rw [hxr] at hc
    have hi : i = r.1.i := modCycleVec_injective D (add_left_cancel hc)
    rcases r.2 with hij | hij
    · left
      apply Subtype.ext
      apply orderedTriangle_ext
      · change r.1.x = x
        exact hxr.symm
      · change r.1.i = i
        exact hi.symm
      · change r.1.j = i
        exact hij.symm.trans hi.symm
    · right
      have hnext : i = next r.1.j := hi.trans hij
      have hj : r.1.j = prev i := by
        have hp := congrArg prev hnext
        rw [prev_next (three_le_length_deletedGrayVectors D hD) r.1.j] at hp
        exact hp.symm
      apply Subtype.ext
      apply orderedTriangle_ext
      · change r.1.x = x
        exact hxr.symm
      · change r.1.i = next (prev i)
        rw [hij, hj]
      · change r.1.j = prev i
        exact hj

def bdForwardTriangle (D : ℕ) (y : Fin D → ZMod (2 * D + 1))
    (hy : coordSum y = permSum D (2 * D + 1)) (k : Fin (deletedGrayVectors D).length) :
    ValidOrderedTriangle D :=
  let x := y - modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) (prev k))
  have hx : coordSum x = 0 := by
    dsimp [x]
    rw [coordSum_sub, hy, coordSum_cycleVec]
    ring
  forwardTriangle D x hx (prev k)

def bdBackwardTriangle (D : ℕ) (y : Fin D → ZMod (2 * D + 1))
    (hy : coordSum y = permSum D (2 * D + 1)) (k : Fin (deletedGrayVectors D).length) :
    ValidOrderedTriangle D :=
  let x := y - modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) (next k))
  have hx : coordSum x = 0 := by
    dsimp [x]
    rw [coordSum_sub, hy, coordSum_cycleVec]
    ring
  backwardTriangle D x hx k

lemma bdForwardTriangle_a_eq (D : ℕ) (y : Fin D → ZMod (2 * D + 1))
    (hy : coordSum y = permSum D (2 * D + 1)) (k : Fin (deletedGrayVectors D).length) :
    (bdForwardTriangle D y hy k).1.a = bLinkAVertex D y hy (prev k) := rfl

lemma bdBackwardTriangle_a_eq (D : ℕ) (y : Fin D → ZMod (2 * D + 1))
    (hy : coordSum y = permSum D (2 * D + 1)) (k : Fin (deletedGrayVectors D).length) :
    (bdBackwardTriangle D y hy k).1.a = bLinkAVertex D y hy (next k) := rfl

lemma bdForwardTriangle_b_eq (D : ℕ) (y : Fin D → ZMod (2 * D + 1))
    (hy : coordSum y = permSum D (2 * D + 1)) (k : Fin (deletedGrayVectors D).length) :
    (bdForwardTriangle D y hy k).1.b = bRoot D y hy := by
  rw [Vertex.mk.injEq]
  refine ⟨rfl, ?_⟩
  change y - modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) (prev k)) +
    modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) (prev k)) = y
  abel_nf

lemma bdBackwardTriangle_b_eq (D : ℕ) (y : Fin D → ZMod (2 * D + 1))
    (hy : coordSum y = permSum D (2 * D + 1)) (k : Fin (deletedGrayVectors D).length) :
    (bdBackwardTriangle D y hy k).1.b = bRoot D y hy := by
  rw [Vertex.mk.injEq]
  refine ⟨rfl, ?_⟩
  change y - modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) (next k)) +
    modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) (next k)) = y
  abel_nf

lemma bdForwardTriangle_d_eq (D : ℕ) (y : Fin D → ZMod (2 * D + 1))
    (hy : coordSum y = permSum D (2 * D + 1)) (k : Fin (deletedGrayVectors D).length)
    (hD : 3 ≤ D) :
    (bdForwardTriangle D y hy k).1.d = bLinkDVertex D y hy k := by
  rw [Vertex.mk.injEq]
  refine ⟨rfl, ?_⟩
  change y - modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) (prev k)) +
    modVec (2 * D + 1) (cycleSum (deletedGrayVectors D) (prev k)) =
      y + modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) k)
  rw [cycleSum, modVec_add, next_prev (three_le_length_deletedGrayVectors D hD) k]
  abel_nf

lemma bdBackwardTriangle_d_eq (D : ℕ) (y : Fin D → ZMod (2 * D + 1))
    (hy : coordSum y = permSum D (2 * D + 1)) (k : Fin (deletedGrayVectors D).length) :
    (bdBackwardTriangle D y hy k).1.d = bLinkDVertex D y hy k := by
  rw [Vertex.mk.injEq]
  refine ⟨rfl, ?_⟩
  change y - modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) (next k)) +
    modVec (2 * D + 1) (cycleSum (deletedGrayVectors D) k) =
      y + modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) k)
  rw [cycleSum, modVec_add]
  abel_nf

lemma bdBackward_ne_bdForward (D : ℕ) (y : Fin D → ZMod (2 * D + 1))
    (hy : coordSum y = permSum D (2 * D + 1)) (k : Fin (deletedGrayVectors D).length)
    (hD : 3 ≤ D) : bdBackwardTriangle D y hy k ≠ bdForwardTriangle D y hy k := by
  intro h
  have hj := congrArg (fun t : ValidOrderedTriangle D ↦ t.1.j) h
  have hn := next_ne_self (three_le_length_deletedGrayVectors D hD) k
  apply hn
  calc
    next k = next (prev k) := congrArg next hj
    _ = k := next_prev (three_le_length_deletedGrayVectors D hD) k

lemma bd_edge_orientation_root (D : ℕ) (y : Fin D → ZMod (2 * D + 1))
    (hy : coordSum y = permSum D (2 * D + 1)) (k : Fin (deletedGrayVectors D).length)
    (hD : 3 ≤ D) :
    ∃ t s : ValidOrderedTriangle D,
      t ≠ s ∧
      Incident t (bRoot D y hy) (bLinkDVertex D y hy k) ∧
      Incident s (bRoot D y hy) (bLinkDVertex D y hy k) ∧
      OrientedEdge t (bRoot D y hy) (bLinkDVertex D y hy k) ∧
      OrientedEdge s (bLinkDVertex D y hy k) (bRoot D y hy) ∧
      ∀ r : ValidOrderedTriangle D,
        Incident r (bRoot D y hy) (bLinkDVertex D y hy k) → r = t ∨ r = s := by
  let t := bdForwardTriangle D y hy k
  let s := bdBackwardTriangle D y hy k
  have hts : t ≠ s := (bdBackward_ne_bdForward D y hy k hD).symm
  refine ⟨t, s, hts, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← bdForwardTriangle_b_eq D y hy k, ← bdForwardTriangle_d_eq D y hy k hD]
    exact ⟨mem_orderedTriangle_b t.1, mem_orderedTriangle_d t.1⟩
  · rw [← bdBackwardTriangle_b_eq D y hy k, ← bdBackwardTriangle_d_eq D y hy k]
    exact ⟨mem_orderedTriangle_b s.1, mem_orderedTriangle_d s.1⟩
  · rw [← bdForwardTriangle_b_eq D y hy k, ← bdForwardTriangle_d_eq D y hy k hD]
    exact orientedEdge_false_b_d t ((triangleSign_false_iff t hD).mpr rfl)
  · rw [← bdBackwardTriangle_b_eq D y hy k, ← bdBackwardTriangle_d_eq D y hy k]
    exact orientedEdge_true_d_b s ((triangleSign_true_iff s).mpr rfl)
  · intro r hr
    have hbr := eq_orderedTriangle_b_of_mem hr.1 (show (bRoot D y hy).tag = .B from rfl)
    have hdr := eq_orderedTriangle_d_of_mem hr.2
      (show (bLinkDVertex D y hy k).tag = .D from rfl)
    have hb := congrArg Vertex.coord hbr
    change y = r.1.x + modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) r.1.i) at hb
    have hxr : r.1.x = y - modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) r.1.i) :=
      eq_sub_of_add_eq hb.symm
    have hd := congrArg Vertex.coord hdr
    change y + modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) k) =
      r.1.x + modVec (2 * D + 1) (cycleSum (deletedGrayVectors D) r.1.j) at hd
    rw [hxr] at hd
    have hsum : modVec (2 * D + 1) (cycleSum (deletedGrayVectors D) r.1.j) =
        modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) r.1.i) +
          modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) k) :=
      sum_eq_of_add_eq_add_sub hd
    have hu := modCycleSum_unique D hD r.1.j _ _
      (exists_permVecMod_cycleVec D r.1.i) (exists_permVecMod_cycleVec D k) hsum.symm
    rcases hu with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · left
      have hir : r.1.i = r.1.j := modCycleVec_injective D hi
      have hkj : k = next r.1.j := modCycleVec_injective D hj
      have hjprev : r.1.j = prev k := by
        have hp := congrArg prev hkj
        rw [prev_next (three_le_length_deletedGrayVectors D hD) r.1.j] at hp
        exact hp.symm
      have hiraw : r.1.i = prev k := hir.trans hjprev
      apply Subtype.ext
      apply orderedTriangle_ext
      · change r.1.x = y - modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) (prev k))
        rw [hiraw] at hxr
        exact hxr
      · change r.1.i = prev k
        exact hiraw
      · change r.1.j = prev k
        exact hjprev
    · right
      have hir : r.1.i = next r.1.j := modCycleVec_injective D hi
      have hkj : k = r.1.j := modCycleVec_injective D hj
      have hirik : r.1.i = next k := hir.trans (congrArg next hkj.symm)
      apply Subtype.ext
      apply orderedTriangle_ext
      · change r.1.x = y - modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) (next k))
        rw [hirik] at hxr
        exact hxr
      · change r.1.i = next k
        exact hirik
      · change r.1.j = k
        exact hkj.symm

lemma ad_edge_orientation {a d : Vertex D (2 * D + 1)}
    (ha : a.tag = .A) (hd : d.tag = .D) (had : (s0696Graph D).Adj a d) (hD : 3 ≤ D) :
    ∃ t s : ValidOrderedTriangle D,
      t ≠ s ∧ Incident t a d ∧ Incident s a d ∧
      OrientedEdge t a d ∧ OrientedEdge s d a ∧
      ∀ r : ValidOrderedTriangle D, Incident r a d → r = t ∨ r = s := by
  rcases a with ⟨ta, x, hx⟩
  rcases d with ⟨td, z, hz⟩
  change ta = .A at ha
  change td = .D at hd
  subst ta
  subst td
  have hx0 : coordSum x = 0 := by simpa [layerSum] using hx
  change ∃ c ∈ deletedModCycleSumSet D, z = x + c at had
  obtain ⟨c, hc, rfl⟩ := had
  obtain ⟨j, rfl⟩ := mem_deletedModCycleSumSet_iff.mp hc
  have ha0 : (⟨.A, x, hx⟩ : Vertex D (2 * D + 1)) =
      (forwardTriangle D x hx0 j).1.a := by
    rw [Vertex.mk.injEq]
    exact ⟨rfl, rfl⟩
  have hd0 : (⟨.D, x + modVec (2 * D + 1) (cycleSum (deletedGrayVectors D) j), hz⟩ :
      Vertex D (2 * D + 1)) = (forwardTriangle D x hx0 j).1.d := by
    rw [Vertex.mk.injEq]
    exact ⟨rfl, rfl⟩
  rw [ha0, hd0]
  exact ad_edge_orientation_root D x hx0 j hD

lemma ab_edge_orientation {a b : Vertex D (2 * D + 1)}
    (ha : a.tag = .A) (hb : b.tag = .B) (hab : (s0696Graph D).Adj a b) (hD : 3 ≤ D) :
    ∃ t s : ValidOrderedTriangle D,
      t ≠ s ∧ Incident t a b ∧ Incident s a b ∧
      OrientedEdge t a b ∧ OrientedEdge s b a ∧
      ∀ r : ValidOrderedTriangle D, Incident r a b → r = t ∨ r = s := by
  rcases a with ⟨ta, x, hx⟩
  rcases b with ⟨tb, y, hy⟩
  change ta = .A at ha
  change tb = .B at hb
  subst ta
  subst tb
  have hx0 : coordSum x = 0 := by simpa [layerSum] using hx
  change ∃ b ∈ deletedModGraySet D, y = x + b at hab
  obtain ⟨b, hb, rfl⟩ := hab
  obtain ⟨i, rfl⟩ := mem_deletedModGraySet_iff.mp hb
  have ha0 : (⟨.A, x, hx⟩ : Vertex D (2 * D + 1)) =
      (forwardTriangle D x hx0 i).1.a := by
    rw [Vertex.mk.injEq]
    exact ⟨rfl, rfl⟩
  have hb0 : (⟨.B, x + modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) i), hy⟩ :
      Vertex D (2 * D + 1)) = (forwardTriangle D x hx0 i).1.b := by
    rw [Vertex.mk.injEq]
    exact ⟨rfl, rfl⟩
  rw [ha0, hb0]
  exact ab_edge_orientation_root D x hx0 i hD

lemma bd_edge_orientation {b d : Vertex D (2 * D + 1)}
    (hb : b.tag = .B) (hd : d.tag = .D) (hbd : (s0696Graph D).Adj b d) (hD : 3 ≤ D) :
    ∃ t s : ValidOrderedTriangle D,
      t ≠ s ∧ Incident t b d ∧ Incident s b d ∧
      OrientedEdge t b d ∧ OrientedEdge s d b ∧
      ∀ r : ValidOrderedTriangle D, Incident r b d → r = t ∨ r = s := by
  rcases b with ⟨tb, y, hy⟩
  rcases d with ⟨td, z, hz⟩
  change tb = .B at hb
  change td = .D at hd
  subst tb
  subst td
  have hy0 : coordSum y = permSum D (2 * D + 1) := by simpa [layerSum] using hy
  change ∃ b ∈ deletedModGraySet D, z = y + b at hbd
  obtain ⟨b, hb, rfl⟩ := hbd
  obtain ⟨k, rfl⟩ := mem_deletedModGraySet_iff.mp hb
  have hb0 : (⟨.B, y, hy⟩ : Vertex D (2 * D + 1)) = bRoot D y hy0 := by
    rw [Vertex.mk.injEq]
    exact ⟨rfl, rfl⟩
  have hd0 : (⟨.D, y + modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) k), hz⟩ :
      Vertex D (2 * D + 1)) = bLinkDVertex D y hy0 k := by
    rw [Vertex.mk.injEq]
    exact ⟨rfl, rfl⟩
  rw [hb0, hd0]
  exact bd_edge_orientation_root D y hy0 k hD

lemma edge_orientation_swap {u v : Vertex D (2 * D + 1)}
    (h : ∃ t s : ValidOrderedTriangle D,
      t ≠ s ∧ Incident t v u ∧ Incident s v u ∧
      OrientedEdge t v u ∧ OrientedEdge s u v ∧
      ∀ r : ValidOrderedTriangle D, Incident r v u → r = t ∨ r = s) :
    ∃ t s : ValidOrderedTriangle D,
      t ≠ s ∧ Incident t u v ∧ Incident s u v ∧
      OrientedEdge t u v ∧ OrientedEdge s v u ∧
      ∀ r : ValidOrderedTriangle D, Incident r u v → r = t ∨ r = s := by
  obtain ⟨t, s, hts, ht, hs, hto, hso, hu⟩ := h
  refine ⟨s, t, hts.symm, ⟨hs.2, hs.1⟩, ⟨ht.2, ht.1⟩, hso, hto, ?_⟩
  intro r hr
  rcases hu r ⟨hr.2, hr.1⟩ with h | h
  · exact Or.inr h
  · exact Or.inl h

lemma s0696_edge_orientation {u v : Vertex D (2 * D + 1)}
    (huv : (s0696Graph D).Adj u v) (hD : 3 ≤ D) :
    ∃ t s : ValidOrderedTriangle D,
      t ≠ s ∧ Incident t u v ∧ Incident s u v ∧
      OrientedEdge t u v ∧ OrientedEdge s v u ∧
      ∀ r : ValidOrderedTriangle D, Incident r u v → r = t ∨ r = s := by
  have huvne : u.tag ≠ v.tag := adj_tag_ne huv
  generalize htu : u.tag = tu
  generalize htv : v.tag = tv
  cases tu <;> cases tv <;>
    first
    | exact (huvne (htu.trans htv.symm)).elim
    | exact ab_edge_orientation htu htv huv hD
    | exact ad_edge_orientation htu htv huv hD
    | exact bd_edge_orientation htu htv huv hD
    | exact edge_orientation_swap
        (ab_edge_orientation (a := v) (b := u) htv htu huv.symm hD)
    | exact edge_orientation_swap
        (ad_edge_orientation (a := v) (d := u) htv htu huv.symm hD)
    | exact edge_orientation_swap
        (bd_edge_orientation (b := v) (d := u) htv htu huv.symm hD)

end

end KiwiLean.S0696
