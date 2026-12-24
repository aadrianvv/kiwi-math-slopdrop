import KiwiLean.R404.TriangularStarNeighborhoodCircuit

/-! A scan difference detects separation of two specified sites.
The two winding arguments used here are the additive versions of
the repository's single-anchor edge-potential and simple-circuit proofs. -/

noncomputable section

open Set Relation Function SimpleGraph
open scoped Classical BigOperators

namespace KiwiLean.R404.Triangular
open PlaneCell

namespace LatticeWalkGraph

def differentialRay (x y a b : Site) : ℤ :=
  DartLoop.lowerRay x.1 x.2 a b-DartLoop.lowerRay y.1 y.2 a b

def differenceScan {a b : Site} (p : latticeWalkGraph.Walk a b) (x y : Site) : ℤ :=
  scan p x.1 x.2-scan p y.1 y.2

private theorem differenceScan_append {a b c : Site} (p : latticeWalkGraph.Walk a b)
    (q : latticeWalkGraph.Walk b c) (x y : Site) :
    differenceScan (p.append q) x y = differenceScan p x y+differenceScan q x y := by
  unfold differenceScan
  rw [scan_append,scan_append]
  omega

private theorem differenceScan_copy {a b a' b' : Site} (p : latticeWalkGraph.Walk a b)
    (ha : a = a') (hb : b = b') (x y : Site) :
    differenceScan (p.copy ha hb) x y = differenceScan p x y := by
  simp only [differenceScan,scan,SimpleGraph.Walk.darts_copy]

private def supportedWalk (S : Set Site) (a b : Site) : Prop :=
  ∃ p : latticeWalkGraph.Walk a b, ∀ z ∈ p.support, z ∈ S

private theorem supportedWalk.refl {S : Set Site} {a : Site} (ha : a ∈ S) :
    supportedWalk S a a := ⟨.nil,by simpa using ha⟩

private theorem supportedWalk.symm {S : Set Site} {a b : Site} (h : supportedWalk S a b) :
    supportedWalk S b a := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p.reverse,by simpa only [SimpleGraph.Walk.support_reverse,List.mem_reverse] using hp⟩

private theorem supportedWalk.trans {S : Set Site} {a b c : Site}
    (h₁ : supportedWalk S a b) (h₂ : supportedWalk S b c) : supportedWalk S a c := by
  obtain ⟨p,hp⟩ := h₁
  obtain ⟨q,hq⟩ := h₂
  exact ⟨p.append q,fun u hu => ((SimpleGraph.Walk.mem_support_append_iff p q).mp hu).elim (hp u) (hq u)⟩

private theorem supportedWalk.edge {S : Set Site} {a b : Site} (h : latticeWalkGraph.Adj a b)
    (ha : a ∈ S) (hb : b ∈ S) : supportedWalk S a b := by
  refine ⟨h.toWalk,?_⟩
  rw [h.support_toWalk]
  intro z hz
  simp at hz
  rcases hz with rfl|rfl <;> assumption

private def walkClass (S : Set Site) (a : Site) : Set Site := {b | supportedWalk S a b}

private theorem walkClass_eq_of_supportedWalk {S : Set Site} {a b : Site} (h : supportedWalk S a b) :
    walkClass S a = walkClass S b := by
  ext c
  exact ⟨fun h' => h.symm.trans h',fun h' => h.trans h'⟩

private def pickSite (S : Set Site) : Site := if h : S.Nonempty then Classical.choose h else 0

private theorem pickSite_mem {S : Set Site} (h : S.Nonempty) : pickSite S ∈ S := by
  rw [pickSite,dite_eq_left h]
  exact Classical.choose_spec h

private def walkBase (S : Set Site) (a : Site) : Site := pickSite (walkClass S a)

private theorem supported_from_walkBase {S : Set Site} {a : Site} (ha : a ∈ S) :
    supportedWalk S (walkBase S a) a :=
  (show supportedWalk S a (walkBase S a) from
    pickSite_mem (show (walkClass S a).Nonempty from ⟨a,supportedWalk.refl ha⟩)).symm

private def differencePotential (S : Set Site) (x y : Site) (a : Site) : ℤ :=
  if ha : a ∈ S then differenceScan (Classical.choose (supported_from_walkBase ha)) x y else 0

/-- If every closed supported walk has zero scan, the scan on
supported edges is the difference of a vertex potential. -/
theorem exists_potential_if_no_differential_winding_walk (S : Set Site) (x y : Site)
    (h : ∀ a (p : latticeWalkGraph.Walk a a), (∀ z ∈ p.support, z ∈ S) → differenceScan p x y = 0) :
    ∃ g : Site → ℤ, ∀ a b, a ∈ S → b ∈ S → adjacent a b →
      differentialRay x y a b = g b - g a := by
  refine ⟨differencePotential S x y,?_⟩
  intro a b ha hb he
  let e : latticeWalkGraph.Adj a b := he
  let p := Classical.choose (supported_from_walkBase ha)
  let q := Classical.choose (supported_from_walkBase hb)
  have hp := Classical.choose_spec (supported_from_walkBase ha)
  have hq := Classical.choose_spec (supported_from_walkBase hb)
  have hBase : walkBase S a = walkBase S b :=
    congrArg pickSite (walkClass_eq_of_supportedWalk (supportedWalk.edge e ha hb))
  let r := q.reverse.copy rfl hBase.symm
  have hr (z : Site) (hz : z ∈ r.support) : z ∈ S := by
    simp only [r,SimpleGraph.Walk.support_copy,SimpleGraph.Walk.support_reverse,List.mem_reverse] at hz
    exact hq z hz
  have hE (z : Site) (hz : z ∈ e.toWalk.support) : z ∈ S := by
    rw [e.support_toWalk] at hz
    simp at hz
    rcases hz with h|h
    · exact h.symm ▸ ha
    · exact h.symm ▸ hb
  have h₁ := h _ ((p.append e.toWalk).append r) (fun z hz =>
    ((SimpleGraph.Walk.mem_support_append_iff (p.append e.toWalk) r).mp hz).elim
      (fun hh => ((SimpleGraph.Walk.mem_support_append_iff p e.toWalk).mp hh).elim (hp z) (hE z)) (hr z))
  have h₂ := h _ (q.append q.reverse) (fun z hz =>
    ((SimpleGraph.Walk.mem_support_append_iff q q.reverse).mp hz).elim (hq z)
      (fun hh => hq z (by simpa only [SimpleGraph.Walk.support_reverse,List.mem_reverse] using hh)))
  have heScan : differenceScan e.toWalk x y = differentialRay x y a b := by
    simp [differenceScan,differentialRay,scan,SimpleGraph.Walk.darts]
  have hrScan : differenceScan r x y = differenceScan q.reverse x y := by
    simp only [r,differenceScan,scan,SimpleGraph.Walk.darts_copy]
  rw [differenceScan_append,differenceScan_append,heScan,hrScan] at h₁
  rw [differenceScan_append] at h₂
  rw [differencePotential,dite_eq_left hb,differencePotential,dite_eq_left ha]
  change differentialRay x y a b = differenceScan q x y - differenceScan p x y
  omega


theorem exists_differential_winding_simple_trace {S : Set Site} {a : Site}
    (p : latticeWalkGraph.Walk a a) (hp : ∀ z ∈ p.support, z ∈ S)
    {x y : Site} (hn : differenceScan p x y ≠ 0) :
    ∃ (C : LatticeCycle) (b : Site) (q : latticeWalkGraph.Walk b b),
      (∀ z ∈ q.support, z ∈ S) ∧ C.vertices ⊆ S ∧ C.trace = trace q ∧
        (∀ z, z ∈ q.support ↔ z ∈ C.vertices) ∧ differenceScan q x y ≠ 0 := by
  let P (n : ℕ) := ∃ (b : Site) (q : latticeWalkGraph.Walk b b),
    q.length = n ∧ (∀ z ∈ q.support, z ∈ S) ∧ differenceScan q x y ≠ 0
  have hP : ∃ n, P n := ⟨p.length,a,p,rfl,hp,hn⟩
  obtain ⟨b,q,qlen,hq,qne⟩ := Nat.find_spec hP
  have minlen {c : Site} (u : latticeWalkGraph.Walk c c)
      (hu : ∀ z ∈ u.support, z ∈ S) (hne : differenceScan u x y ≠ 0) :
      q.length ≤ u.length := qlen.symm ▸ Nat.find_min' hP ⟨c,u,rfl,hu,hne⟩
  have simpleNat {i j : ℕ} (hi : i < q.length) (hj : j < q.length)
      (hij : q.getVert i = q.getVert j) : i = j := by
    wlog lt : i ≤ j generalizing i j
    · exact (this hj hi hij.symm (by omega)).symm
    by_contra! hne
    let s := q.drop i
    let j' := j-i
    have e : s.getVert j' = q.getVert i := by
      simp only [s,SimpleGraph.Walk.drop_getVert,j']
      rw [show i+(j-i)=j by omega]
      exact hij.symm
    let middle : latticeWalkGraph.Walk (q.getVert i) (q.getVert i) := (s.take j').copy rfl e
    let remaining : latticeWalkGraph.Walk b b := (q.take i).append ((s.drop j').copy e rfl)
    have hSmem {z : Site} (hz : z ∈ s.support) : z ∈ S := by
      rw [SimpleGraph.Walk.drop_support_eq_support_drop_min] at hz
      exact hq z (List.mem_of_mem_drop hz)
    have hMid z (hz : z ∈ middle.support) : z ∈ S := by
      simp only [middle,SimpleGraph.Walk.support_copy,SimpleGraph.Walk.support_take] at hz
      exact hSmem (List.mem_of_mem_take hz)
    have hOmit z (hz : z ∈ remaining.support) : z ∈ S := by
      simp only [remaining,SimpleGraph.Walk.mem_support_append_iff,SimpleGraph.Walk.support_copy] at hz
      rcases hz with hz|hz
      · rw [SimpleGraph.Walk.support_take] at hz
        exact hq z (List.mem_of_mem_take hz)
      · rw [SimpleGraph.Walk.drop_support_eq_support_drop_min] at hz
        exact hSmem (List.mem_of_mem_drop hz)
    have midLt : middle.length < q.length := by
      simp only [middle,SimpleGraph.Walk.length_copy,SimpleGraph.Walk.take_length,
        s,SimpleGraph.Walk.drop_length,j']
      omega
    have omitLt : remaining.length < q.length := by
      simp only [remaining,SimpleGraph.Walk.length_append,SimpleGraph.Walk.length_copy,
        SimpleGraph.Walk.take_length,SimpleGraph.Walk.drop_length,s,j']
      omega
    have he₁ : differenceScan (q.take i) x y + differenceScan s x y = differenceScan q x y := by
      dsimp only [s]
      rw [← differenceScan_append,SimpleGraph.Walk.append_take_drop_eq]
    have he₂ : differenceScan (s.take j') x y + differenceScan (s.drop j') x y = differenceScan s x y := by
      rw [← differenceScan_append,SimpleGraph.Walk.append_take_drop_eq]
    have he₃ : differenceScan middle x y + differenceScan remaining x y = differenceScan q x y := by
      simp only [middle,remaining,differenceScan_copy,differenceScan_append]
      omega
    by_cases hmiddle : differenceScan middle x y = 0
    · have hnot : differenceScan remaining x y ≠ 0 := by omega
      exact (not_le_of_gt omitLt) (minlen remaining hOmit hnot)
    · exact (not_le_of_gt midLt) (minlen middle hMid hmiddle)
  have hl : 0 < q.length := by
    by_contra! hz
    have hn' : q.length = 0 := by omega
    have hz' : q.Nil := SimpleGraph.Walk.length_eq_zero_iff.mp hn'
    exact qne (by simp [hz'.eq_nil,differenceScan,scan])
  obtain ⟨n,hlen⟩ := Nat.exists_eq_add_one_of_ne_zero hl.ne'
  let v (i : Fin (n+2)) := q.getVert i.val
  let C : LatticeCycle := ⟨n,v,by simp [v,← hlen],
    fun i j he => Fin.ext (simpleNat (by have hi := i.isLt; omega) (by have hj := j.isLt; omega) he),
    fun i => q.adj_getVert_succ (by have hi := i.isLt; omega)⟩
  refine ⟨C,b,q,hq,?_,?_,?_,qne⟩
  · rintro z ⟨i,rfl⟩
    exact hq _ (q.getVert_mem_support i.val)
  · ext z
    constructor
    · intro hz
      obtain ⟨e,he⟩ := mem_iUnion.mp hz
      obtain ⟨i,_,ei⟩ := Finset.mem_image.mp e.property
      have hi : i.val < q.darts.length := by simpa [hlen] using i.isLt
      refine ⟨q.darts[i.val],List.getElem_mem hi,?_⟩
      rw [SimpleGraph.Walk.darts_getElem_eq_getVert]
      change (q.getVert i.val,q.getVert (i.val+1)) = e.val at ei
      rw [← ei] at he
      exact he
    · rintro ⟨e,he,hz⟩
      obtain ⟨i,hi,ei⟩ := List.getElem_of_mem he
      have hi' : i < n+1 := by simpa [hlen] using hi
      let k : Fin (n+1) := ⟨i,hi'⟩
      have hmem : (C.vertex k.castSucc,C.vertex k.succ) ∈ C.edges :=
        Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩
      refine mem_iUnion.mpr ⟨⟨_,hmem⟩,?_⟩
      rw [← ei,SimpleGraph.Walk.darts_getElem_eq_getVert] at hz
      exact hz
  · intro z
    constructor
    · intro hz
      obtain ⟨i,hi,hi'⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hz
      exact ⟨⟨i,by change i < n+2; omega⟩,hi⟩
    · rintro ⟨i,rfl⟩
      exact q.getVert_mem_support i.val

#print axioms exists_potential_if_no_differential_winding_walk
#print axioms exists_differential_winding_simple_trace

end LatticeWalkGraph
end KiwiLean.R404.Triangular
