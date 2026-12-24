import KiwiLean.R404.MixMove

/-! # Simultaneous exterior comparison at separated marked points -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Bridge
open Set Filter MeasureTheory Clock GPSLocal GPSLocal.Splice GPSMarks
open KiwiLean.R398.Arm
open scoped Classical
variable {E F : Set Config} {S V : Set Site} {R ε : ℝ} {s r : ℕ}
variable {A W : Finset Site} {i : Site} {L : ℕ}

def marked (R : ℝ) (s : ℕ) (W A : Finset Site) :=
  {w : Config | ∀ i ∈ A, w ∈ annulusAt R (if i ∈ W then s else 0) i}

def holes (R : ℝ) (s : ℕ) (A : Finset Site) :=
  {w : Config | ∀ i ∈ A, w ∈ annulusAt R s i}

def Outside (A : Finset Site) (r : ℕ) (E : Set Config) :=
  ∃ S : Set Site, S.Finite ∧ ReadsColors S E ∧
    ∀ i ∈ A, ∀ x ∈ S, x = i ∨ r < latticeDist i x

theorem marked_reads (rp : 0 ≤ R) (size : 2*(R+2) ≤ L) (s : ℕ) (W A : Finset Site) :
    ReadsColors (disks L A) (marked R s W A) := by
  intro u v eq
  apply forall₂_congr
  intro i hi
  exact annulusAt_reads rp size _ i (fun {_} hx => eq (mem_iUnion₂.mpr ⟨i,hi,hx.1⟩))

theorem marked_full (R : ℝ) (s : ℕ) (A : Finset Site) : marked R s A A = holes R s A := by
  ext w
  exact forall₂_congr fun i hi => by rw [ite_eq_left hi]

theorem marked_empty (rp : 0 ≤ R) (s : ℕ) (A : Finset Site) :
    marked R s ∅ A = exits R A := by
  ext w
  simp [marked,exits,annulusAt,annulus_zero rp,exitAt]

theorem marked_erase (R : ℝ) (s : ℕ) (miss : i ∉ W) (hi : i ∈ A) :
    marked R s W A = annulusAt R 0 i ∩ marked R s W (A.erase i) ∧
      marked R s (insert i W) A = annulusAt R s i ∩ marked R s W (A.erase i) := by
  have move (U : Finset Site) (same : ∀ j, j ≠ i → (j ∈ U ↔ j ∈ W)) :
      marked R s U A = annulusAt R (if i ∈ U then s else 0) i ∩ marked R s W (A.erase i) := by
    ext w
    constructor
    · intro yes
      refine ⟨yes i hi,fun j hj => ?_⟩
      obtain ⟨ne,inA⟩ := Finset.mem_erase.mp hj
      simpa only [same j ne] using yes j inA
    rintro ⟨a,b⟩ j hj
    by_cases ne : j = i
    · subst j;exact a
    simpa only [same j ne] using b j (Finset.mem_erase.mpr ⟨ne,hj⟩)
  exact ⟨by simpa only [ite_eq_right miss] using move W (fun _ _ => Iff.rfl),
    by simpa only [Finset.mem_insert_self,ite_true] using
      move (insert i W) (fun j ne => by simp [ne])⟩

theorem replace_all (rp : 0 ≤ R) (size : 2*(R+2) ≤ L)
    (sep : Spaced A (2*L+1)) (pos : 0 < mass (exits R A)) (out : Outside A r E)
    (cmp : ∀ {G : Set Config}, Remote r G → |diskLaw R 0 G - diskLaw R s G| < ε) :
    |probe (exits R A) E - probe (holes R s A) E| ≤ A.card * ε := by
  obtain ⟨S,fin,e,far⟩ := out
  have step (W : Finset Site) (sub : W ⊆ A) :
      |probe (exits R A) E - probe (marked R s W A) E| ≤ W.card * ε := by
    induction W using Finset.induction_on with
    | empty => simp [marked_empty rp]
    | @insert i W miss ih =>
      have hi := sub (Finset.mem_insert_self ..)
      have hd := ih (fun _ hx => sub (Finset.mem_insert_of_mem hx))
      let B := A.erase i
      have off : Disjoint (boxAround i L) (disks L B) := by
        apply disjoint_left.mpr
        intro z hz h'
        obtain ⟨j,hj,b⟩ := mem_iUnion₂.mp h'
        obtain ⟨ne,h⟩ := Finset.mem_erase.mp hj
        have dx := sep i hi j h ne.symm
        have tri := latticeDist_triangle i z j
        rw [latticeDist_comm z j] at tri
        have a : latticeDist i z ≤ L := hz
        have c : latticeDist j z ≤ L := b
        omega
      have vf : (disks L B).Finite := B.finite_toSet.biUnion fun _ _ => finite_boxAround _ _
      have incl : exits R A ⊆ marked R s W B := by
        intro w hit j hj
        exact ⟨_,fun {_} _ => rfl,hit j (Finset.mem_erase.mp hj).2⟩
      have paid := replace_one rp size fin vf e (marked_reads rp size s W B) (far i hi)
        off @cmp (pos.trans_le (measureReal_mono incl))
      have eq := marked_erase R s miss hi
      apply (abs_sub_le _ (probe (marked R s W A) E) _).trans
      rw [Finset.card_insert_of_notMem miss,Nat.cast_succ,add_mul,one_mul]
      apply add_le_add hd
      rw [eq.1,eq.2]
      exact paid
  simpa only [marked_full] using step A Finset.Subset.rfl

#print axioms replace_all
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Bridge
