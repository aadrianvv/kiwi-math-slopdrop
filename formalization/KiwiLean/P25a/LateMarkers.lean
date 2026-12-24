import KiwiLean.P25a.PairedSwitches

/-! R407. Crossed shifts from R418/DiagonalCrossedShifts with the
exact pair-coding criterion in place of a growth premise. This first
gives readout at the last active column. -/

namespace KiwiLean.P25a.NoPairCoding
open Finset KiwiLean.R418
set_option autoImplicit false

variable {α κ : Type*} [LinearOrder κ]

private def crossingPair {x y : κ} (xy : x<y) : Fin 2 ↪o κ := by
  let f (i : Fin 2) := if i=0 then x else y
  have inc : StrictMono f := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro j
    have hj : j=0 := Subsingleton.elim _ _
    subst j
    simpa [f] using xy
  exact .ofStrictMono f inc

private theorem tuple_pair_truth (G : Subgroup (Equiv.Perm α)) (F : Finset α) {w : ℕ}
    (I : κ → Fin w → α) (T : (Fin w → α) → (Fin w → α) → α → Prop)
    (inv : ∀g : G, (∀x∈F,g.val x=x) → ∀r s y,T (g.val ∘ r) (g.val ∘ s) (g.val y) ↔ T r s y)
    (p q : Fin 2 ↪o κ) (y : α)
    (hm : MatchOrbit (pointTupleAction G F w) {Sum.inl y}
      ((fun k => Sum.inr (I k)) ∘ p) ((fun k => Sum.inr (I k)) ∘ q)) :
    T (I (p 0)) (I (p 1)) y ↔ T (I (q 0)) (I (q 1)) y := by
  obtain ⟨_,⟨g,hg,rfl⟩,fix,mv⟩ := hm
  have fy : g y = y := Sum.inl.inj (fix _ (mem_singleton_self _))
  have rows (i : Fin 2) : g ∘ I (p i) = I (q i) := Sum.inr.inj (mv i)
  have hi := inv ⟨g,hg.1⟩ hg.2 (I (p 0)) (I (p 1)) y
  change T (g ∘ I (p 0)) (g ∘ I (p 1)) (g y) ↔ _ at hi
  rw [rows 0,rows 1,fy] at hi
  exact hi.symm

/-- Semantic two-coordinate crossing is already impossible on an actual
indiscernible tuple row, with the singleton marker and finite real names
interpreted in the original permutation group. -/
theorem forbid_crossing [Infinite α] [Infinite κ]
    (G : Subgroup (Equiv.Perm α)) (oligo : ∀n, Finite (TupleOrbits G α n))
    (nocode : NoPairCoding G Set.univ)
    (F : Finset α) {w : ℕ} (I : κ → Fin w → α) (ind : TupleRowIndiscernible G F I)
    (T : (Fin w → α) → (Fin w → α) → α → Prop)
    (inv : ∀g : G, (∀x∈F,g.val x=x) → ∀r s y,T (g.val ∘ r) (g.val ∘ s) (g.val y) ↔ T r s y)
    (y : α) {a b c d : κ} (ab : a<b) (bc : b<c) (cd : c<d)
    (pos : T (I b) (I c) y) (left : ¬T (I a) (I c) y) (right : ¬T (I b) (I d) y) : False := by
  apply intersect nocode oligo F I ind y (a:=a) (b:=b) (c:=c) (d:=d) _ _ bc
  · refine ⟨ab,2,crossingPair (ab.trans bc),crossingPair bc,0,rfl,rfl,?_,?_⟩
    · intro j ne
      have eq : j=1 := by omega
      subst j; rfl
    · intro hm
      exact left ((tuple_pair_truth G F I T inv _ _ y hm).mpr pos)
  · refine ⟨cd,2,crossingPair bc,crossingPair (bc.trans cd),1,rfl,rfl,?_,?_⟩
    · intro j ne
      have eq : j=0 := by omega
      subst j; rfl
    · intro hm
      exact right ((tuple_pair_truth G F I T inv _ _ y hm).mp pos)

variable [DecidableEq α] {G : Subgroup (Equiv.Perm α)} {F : Finset α}

private theorem negative_tags_uniform [Infinite α]
    (A : DiagonalMarkerFamily G F) (oligo : ∀n, Finite (TupleOrbits G α n))
    (nocode : NoPairCoding G Set.univ)
    {m j : ℤ} (hm : 0<m) (hj : j<0) (z : α) (hit : A.test (A.row m) (A.tag 0) z) :
    A.test (A.row m) (A.tag j) z := by
  by_contra absent
  let I (i : ℤ) : Fin (A.width+1) → α := Fin.snoc (A.row i) (A.tag i)
  let T (u v : Fin (A.width+1) → α) (y : α) := A.test (Fin.init v) (u (Fin.last A.width)) y
  have ind : TupleRowIndiscernible G F I := by
    intro n p q
    obtain ⟨g,hg,move⟩ := A.paired n p q
    exact ⟨g,fun x hx => hg x (mem_insert_of_mem hx),move⟩
  have inv (g : G) (hg : ∀x∈F,g.val x=x) (u v : Fin (A.width+1) → α) (y : α) :
      T (g.val ∘ u) (g.val ∘ v) (g.val y) ↔ T u v y := A.invariant g hg _ _ _
  have val (u v : ℤ) : T (I u) (I v) z ↔ A.test (A.row v) (A.tag u) z := by simp [T,I]
  apply forbid_crossing G oligo nocode F I ind T inv z hj hm (show m<m+1 by omega) ((val _ _).mpr hit)
  · exact fun h => absent ((val _ _).mp h)
  · intro h
    have eq := A.functional z 0 m (m+1) hit ((val _ _).mp h)
    omega

private def loneIndex (t : ℤ) : Fin 1 ↪o ℤ := .ofStrictMono (fun _ => t) (by
  intro i j h
  have e := Subsingleton.elim i j
  exact (ne_of_lt h e).elim)

private theorem tag_mobile (A : DiagonalMarkerFamily G F) (t : ℤ) : ∃h : G, h.val (A.tag 0)=A.tag t := by
  obtain ⟨h,_,move⟩ := A.paired 1 (loneIndex 0) (loneIndex t)
  refine ⟨h,?_⟩
  have constant (z : ℤ) : (loneIndex z) (0 : Fin 1)=z := rfl
  have m := move (0 : Fin 1) (Fin.last A.width)
  simp only [Fin.snoc_last] at m
  rw [constant 0,constant t] at m
  exact m

/-- All the powers needed on a specified integer buffer are powers of
one *actual* move of the original group. -/
private theorem diagonal_buffer_shift (A : DiagonalMarkerFamily G F) (N : ℕ) :
    ∃g : G, (∀k : ℕ, ∀x∈insert (A.tag 0) F, (g^k).val x=x) ∧
      ∀(k : ℕ) (s : ℤ), -(N : ℤ) ≤ s → s+k ≤ N → (g^k).val ∘ A.row s = A.row (s+k) := by
  let p : Fin (2*N+1) ↪o ℤ := .ofStrictMono (fun t => (t.val : ℤ)-N) (by
    intro i j h; have hh : i.val<j.val := h; dsimp only; omega)
  let q : Fin (2*N+1) ↪o ℤ := .ofStrictMono (fun t => (t.val : ℤ)-N+1) (by
    intro i j h; have hh : i.val<j.val := h; dsimp only; omega)
  obtain ⟨g,hg,move⟩ := A.over_tag 0 _ p q
  have step (s : ℤ) (lo : -(N:ℤ)≤s) (hi : s≤N) : g.val ∘ A.row s = A.row (s+1) := by
    let t : Fin (2*N+1) := ⟨(s+N).toNat,by omega⟩
    have hp : p t=s := by change (((s+N).toNat:ℤ)-N)=s; omega
    have hq : q t=s+1 := by change (((s+N).toNat:ℤ)-N+1)=s+1; omega
    have h := funext (move t)
    change g.val ∘ A.row (p t) = A.row (q t) at h
    rwa [hp,hq] at h
  refine ⟨g,?_,?_⟩
  · intro k x hx
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ']; exact (congrArg g.val ih).trans (hg x hx)
  · intro k
    induction k with
    | zero => intro s _ _; simp
    | succ k ih =>
      intro s lo hi
      calc (g^(k+1)).val ∘ A.row s = g.val ∘ ((g^k).val ∘ A.row s) := by rw [pow_succ']; rfl
           _ = g.val ∘ A.row (s+k) := congrArg (g.val ∘ ·) (ih s lo (by omega))
           _ = A.row ((s+k)+1) := step (s+k) (by omega) (by omega)
           _ = _ := by congr 1; omega

structure LateMarkerTable (A : DiagonalMarkerFamily G F) (m : ℕ) where
  left : Fin m → Fin A.width → α
  right : Fin m → α
  cell : Fin m × Fin m → α
  mobile : ∀u, ∃g : G,g.val (A.tag 0)=cell u
  active : ∀u r,A.test (left r) (cell u) (right u.1) ↔ r=u.2
  late : ∀u t r, u.1<t → ¬A.test (left r) (cell u) (right t)

theorem late_marker_table [Infinite α]
    (A : DiagonalMarkerFamily G F) (oligo : ∀n, Finite (TupleOrbits G α n))
    (nocode : NoPairCoding G Set.univ) (m : ℕ) : Nonempty (LateMarkerTable A m) := by
  obtain ⟨g,fix,shift⟩ := diagonal_buffer_shift A (3*m+3)
  let x (r : Fin m) : ℤ := -(r.val : ℤ)-1
  let left (r : Fin m) := A.row (x r)
  let right (i : Fin m) := (g^i.val).val A.base
  let cell (u : Fin m × Fin m) := (g^u.1.val).val (A.tag (x u.2-u.1.val))
  have fg (k : ℕ) : ∀a∈F, (g^k).val a=a := fun a ha => fix k a (mem_insert_of_mem ha)
  have reindex (r i : Fin m) : (g^i.val).val ∘ A.row (x r-i.val) = left r := by
    have hi := i.isLt
    have hr := r.isLt
    have eq : (x r-i.val)+(i.val:ℤ)=x r := by omega
    exact (shift i.val _ (by dsimp [x]; omega) (by dsimp [x]; omega)).trans (congrArg A.row eq)
  refine ⟨⟨left,right,cell,?_,?_,?_⟩⟩
  · intro u
    obtain ⟨h,hm⟩ := tag_mobile A (x u.2-u.1.val)
    exact ⟨g^u.1.val*h,congrArg (g^u.1.val).val hm⟩
  · intro u r
    have h := (A.invariant (g^u.1.val) (fg _) (A.row (x r-u.1.val)) (A.tag (x u.2-u.1.val)) A.base).trans
      (A.diagonal (x r-u.1.val) (x u.2-u.1.val))
    rw [reindex] at h
    refine h.trans ⟨?_,fun e => e ▸ rfl⟩
    intro eq
    apply Fin.ext
    dsimp [x] at eq
    omega
  · intro u t r lt h
    let k := t.val-u.1.val
    have kpos : 0<(k:ℤ) := by dsimp [k]; change u.1.val<t.val at lt; omega
    have add : u.1.val+k=t.val := by dsimp [k]; change u.1.val<t.val at lt; omega
    let z := (g^k).val A.base
    have sk : (g^k).val ∘ A.row 0 = A.row (k:ℤ) := by
      have ht := t.isLt
      simpa only [zero_add] using shift k 0 (by omega) (by dsimp [k]; omega)
    have start := (A.invariant (g^k) (fg k) (A.row 0) (A.tag 0) A.base).mpr ((A.diagonal 0 0).mpr rfl)
    rw [sk,fix k (A.tag 0) (mem_insert_self ..)] at start
    have forced := negative_tags_uniform A oligo nocode kpos (j:=x u.2-u.1.val) (by dsimp [x]; omega) z start
    have movedZ : (g^u.1.val).val z=right t := by
      change (g^u.1.val*g^k).val A.base=(g^t.val).val A.base
      rw [←pow_add,add]
    have bad : A.test (A.row (x r-u.1.val)) (A.tag (x u.2-u.1.val)) z := by
      apply (A.invariant (g^u.1.val) (fg _) _ _ _).mp
      rwa [reindex,movedZ]
    have eq := A.functional z (x u.2-u.1.val) (x r-u.1.val) k bad forced
    dsimp [x] at eq
    omega

#print axioms late_marker_table
end KiwiLean.P25a.NoPairCoding
