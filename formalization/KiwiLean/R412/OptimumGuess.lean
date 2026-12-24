import KiwiLean.R412.GreedyRun
import KiwiLean.R412.PrintGaps
import KiwiLean.R412.ConeDistance
import KiwiLean.R412.UsedRunCuts
import KiwiLean.R412.UsedRoute

/-!
# R412: the connected-source line order

The next greedy insertion in the whole source costs at most two,
because a connected cut contains a unit edge. This gives the linear
diameter bound needed to justify a bounded integer distortion guess.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
namespace KiwiLean.R412.Routing.Greedy
open Markers

variable {X : Type*} {G : SimpleGraph X} (hc : G.Connected)

private lemma crosses {x y : X} (p : G.Walk x y) (l : List X)
    (hx : x ∈ l) (hy : y ∉ l) :
    ∃ a ∈ l, ∃ b ∉ l, G.Adj a b := by
  induction p with
  | nil => contradiction
  | @cons u v w huv q ih =>
    by_cases h : v ∈ l
    · exact ih h hy
    exact ⟨u,hx,v,h,huv⟩

include hc
variable [DecidableEq X]

private theorem connected_cost (k : ℕ) (l r : List X) (hl : l ≠ []) (hk : r.length ≤ k)
    (hu : ∀ a, a ∈ l ∨ a ∈ r) :
    variation G (run G.dist k l r) ≤ variation G l + 2*k := by
  induction k generalizing l r with
  | zero => simp [run]
  | succ k ih =>
    cases l with
    | nil => contradiction
    | cons x l =>
      cases r with
      | nil =>
        rw [run]
        exact le_add_of_nonneg_right (by positivity)
      | cons y r =>
        let a := x::l
        let b := y::r
        let p := least G.dist (x,y) (a.product b)
        have hp : p ∈ (x,y)::a.product b ∧
            ∀ z ∈ (x,y)::a.product b, G.dist p.1 p.2 ≤ G.dist z.1 z.2 :=
          least_spec G.dist (x,y) (a.product b)
        have hmem : p.1 ∈ a ∧ p.2 ∈ b := by
          rcases List.mem_cons.mp hp.1 with h|h
          · simp [h,a,b]
          exact List.mem_product.mp h
        have hsmall : G.dist p.1 p.2 ≤ 1 := by
          by_cases h : y ∈ a
          · have hy : (y,y) ∈ (x,y)::a.product b :=
              List.mem_cons_of_mem _ (List.mem_product.mpr ⟨h,List.mem_cons_self ..⟩)
            exact (hp.2 _ hy).trans (by simp)
          obtain ⟨w⟩ := hc x y
          obtain ⟨u,hu',v,hv,he⟩ := crosses w a (List.mem_cons_self ..) h
          have ht : (u,v) ∈ (x,y)::a.product b :=
            List.mem_cons_of_mem _ (List.mem_product.mpr ⟨hu',(hu v).resolve_left hv⟩)
          exact (hp.2 _ ht).trans_eq (SimpleGraph.dist_eq_one_iff_adj.mpr he)
        let a' := place p.1 p.2 a
        let b' := b.erase p.2
        have hm : a'.Perm (p.2::a) := place_perm _ _ _
        have he : (a' ++ b').Perm (a ++ b) :=
          (hm.append_right b').trans (List.perm_middle.symm.trans
            ((List.perm_cons_erase hmem.2).symm.append_left a))
        have hg : a' ≠ [] := List.ne_nil_of_mem (hm.mem_iff.mpr (List.mem_cons_self ..))
        have hb : b'.length ≤ k := by
          unfold b'
          rw [List.length_erase_of_mem hmem.2]
          change (y::r).length - 1 ≤ _
          omega
        have hrec := ih a' b' hg hb (fun z =>
          List.mem_append.mp (he.mem_iff.mpr (List.mem_append.mpr (hu z))))
        have hv : variation G a' ≤ variation G a + 2*gd G p.1 p.2 :=
          (place_cost hc _ _ a hmem.1).1
        have hd : gd G p.1 p.2 ≤ 1 := by unfold gd; exact_mod_cast hsmall
        rw [run]
        change variation G (run G.dist k a' b') ≤ variation G a + 2*((k+1:ℕ):ℝ)
        rw [Nat.cast_add,Nat.cast_one]
        linarith

theorem connected_order [Fintype X] (l : List X) (hn : l.Nodup) (hu : ∀ x, x ∈ l) :
    let m := order G.dist l
    m.Nodup ∧ (∀ x, x ∈ m) ∧ variation G m ≤ 2*Fintype.card X := by
  intro m
  have hp := (order_spec hc l hn).1
  refine ⟨hn.perm hp.symm,fun x => hp.mem_iff.mpr (hu x),?_⟩
  have hx : l.length ≤ Fintype.card X := hn.length_le_card
  cases l with
  | nil => simp [m,order,variation]
  | cons x l =>
    have hh := connected_cost hc l.length [x] l (by simp) le_rfl (fun z => by
      simpa using hu z)
    rw [List.length_cons] at hx
    have hl : (l.length:ℝ) ≤ Fintype.card X := by exact_mod_cast (show l.length ≤ Fintype.card X from by omega)
    change variation G (run G.dist l.length [x] l) ≤ _
    rw [show variation G [x] = 0 from rfl] at hh
    linarith

#print axioms connected_order
end KiwiLean.R412.Routing.Greedy

/-!
# R412: the linear fallback in the original host

Put every source vertex in order inside a single edge. Charge each
gap at least one, or the distance between its projected endpoints,
whichever is larger. This makes shortcuts through the remaining
host harmless even when the chosen edge is a loop. The other
vertices and edges of the host are kept, not contracted away.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 600000
open Finset
namespace KiwiLean.R412.Routing.Line
open Markers Stretch.Cone.Run

variable {V E X : Type} (H : Diagram V E) (x : X)

abbrev bare : H.Split V where
  vertex := Function.Embedding.refl _
  inner _ := []
  simple _ := List.nodup_nil
  fresh _ _ h := by simp at h
  disjoint _ _ _ h := by simp at h
  covers y := .inl ⟨y,rfl⟩

abbrev paper := (bare H).diagram.turn (fun _ => false)

variable [DecidableEq E]

def project : X ⊕ V → X := Sum.elim id (fun _ => x)

def frame (e : E) (d : X → X → ℕ) (l : List X) : Frame (X ⊕ V) E where
  path f := Sum.inr (H.src f) ::
    ((if f = e then l.map Sum.inl else []) ++ [Sum.inr (H.dst f)])
  fee _ a b := max 1 (d (project x a) (project x b))

def split (e : E) (l : List X) (hn : l.Nodup) (hl : ∀ a, a ∈ l) :
    (paper H).Split (X ⊕ V) where
  vertex := ⟨Sum.inr,Sum.inr_injective⟩
  inner f := if f.1 = e then l.map Sum.inl else []
  simple f := by
    split
    · exact hn.map Sum.inl_injective
    exact List.nodup_nil
  fresh f a ha u := by
    split at ha
    · obtain ⟨y,_,rfl⟩ := List.mem_map.mp ha
      exact fun h => nomatch h
    simp at ha
  disjoint f g _ hf hg := by
    have hu : f.1 = e := by split at hf; assumption; simp at hf
    have hv : g.1 = e := by split at hg; assumption; simp at hg
    apply Sigma.ext (hu.trans hv.symm)
    exact heq_of_eq (@Subsingleton.elim (Fin 1) inferInstance _ _)
  covers a := by
    cases a with
    | inr v => exact .inl ⟨v,rfl⟩
    | inl z =>
      refine .inr ⟨⟨e,0⟩,?_⟩
      change Sum.inl z ∈ (if e = e then l.map (Sum.inl : X → X ⊕ V) else [])
      rw [ite_eq_left rfl]
      exact List.mem_map.mpr ⟨z,hl z,rfl⟩

theorem path_eq (e : E) (d : X → X → ℕ) {l : List X} (hn : l.Nodup)
    (hl : ∀ a, a ∈ l) (f : (bare H).Gap) :
    (split H e l hn hl).path f = (frame H x e d l).path f.1 := by
  obtain ⟨g,i⟩ := f
  have he : i = 0 := @Subsingleton.elim (Fin 1) inferInstance _ _
  subst i
  rfl

theorem realizes [Fintype V] (e : E) (d : X → X → ℕ) {l : List X}
    (hn : l.Nodup) (hl : ∀ a, a ∈ l) :
    H.Realizes (frame H x e d l).net := by
  let S := split H e l hn hl
  let Z := frame H x e d l
  let c := fun (f : (bare H).Gap) => Z.fee f.1
  have he : S.tariff c = Z.net := by
    funext a b n
    apply propext
    constructor
    · rintro ⟨f,hf,hc⟩
      rw [show S.path f = _ from path_eq H x e d hn hl f] at hf
      exact ⟨f.1,hf,hc⟩
    rintro ⟨g,hg,hc⟩
    refine ⟨⟨g,0⟩,?_,hc⟩
    rw [show S.path ⟨g,0⟩ = _ from path_eq H x e d hn hl ⟨g,0⟩]
    exact hg
  have hp : Positive (S.tariff c) := by
    rintro a b n ⟨f,_,rfl⟩
    exact lt_of_lt_of_le Nat.one_pos (le_max_left ..)
  obtain ⟨p,hp',he'⟩ := S.lengths c hp
  exact ⟨V,inferInstance,bare H,fun _ => false,S,p,hp',he'.trans he⟩

variable {G : SimpleGraph X} (hc : G.Connected)

def Valid (H : Diagram V E) (G : SimpleGraph X) (K : ℝ) (Z : Frame (X ⊕ V) E) :=
  H.Realizes Z.net ∧ Positive Z.net ∧ Function.Injective (Sum.inl : X → X ⊕ V) ∧
  ∀ a b, gd G a b ≤ distance Z.net (.inl a) (.inl b) ∧
    (distance Z.net (.inl a) (.inl b) : ℝ) ≤ K * gd G a b

include hc in
theorem installed (e : E) {l : List X} (hn : l.Nodup) :
    Installed (fun u v => (frame H x e G.dist l).net (Sum.inl u) (Sum.inl v)) G l := by
  intro u v huv
  have hu : u ≠ v := by simpa using hn.sublist huv.sublist
  refine ⟨e,?_,max_eq_right (hc.pos_dist_of_ne hu)⟩
  obtain ⟨s,t,rfl⟩ := huv
  refine ⟨Sum.inr (H.src e) :: s.map Sum.inl, t.map Sum.inl ++ [Sum.inr (H.dst e)],?_⟩
  simp [frame,List.append_assoc]

include hc in
theorem linear [Fintype V] [Fintype X] (e : E) {l : List X} (hn : l.Nodup)
    (hl : ∀ a, a ∈ l) (hv : variation G l ≤ 2*Fintype.card X) :
    Valid H G (2*Fintype.card X) (frame H x e G.dist l) := by
  let Z := frame H x e G.dist l
  have hp : Positive Z.net := by
    rintro a b n ⟨f,_,rfl⟩
    exact lt_of_lt_of_le Nat.one_pos (le_max_left ..)
  have he : Lower Z.net G (project x) := by
    rintro a b n ⟨f,_,rfl⟩
    exact Nat.cast_le.mpr (le_max_right ..)
  refine ⟨realizes H x e G.dist hn hl,hp,
    metric_embedding hc Sum.inl (project x) (fun _ => rfl) he ?_⟩
  intro u v _
  exact (((installed H x hc e hn).connect (hl u) (hl v)).mono hv).map Sum.inl
    (fun _ _ _ h => h)

variable [Fintype X] [DecidableEq X]

def fallback (e : E) (g : Adj X) (l : List X) :=
  let d := fun a b => rank g b a
  frame H x e d (Greedy.order d l)

include hc in
theorem fallback_valid [Fintype V] (e : E) {g : Adj X} (hg : Represents g G)
    {l : List X} (hn : l.Nodup) (hl : ∀ a, a ∈ l) :
    Valid H G (2*Fintype.card X) (fallback H x e g l) := by
  have hd : (fun a b => rank g b a) = G.dist := funext fun a => funext (hg.dist_eq a)
  obtain ⟨h₁,h₂,h₃⟩ := Greedy.connected_order hc l hn hl
  rw [fallback,hd]
  exact linear H x hc e h₁ h₂ h₃

#print axioms fallback_valid
end KiwiLean.R412.Routing.Line

/-! Connectedness of an actual subdivision is inherited from its
base diagram. This also supplies the whole-space hypothesis of
the canonical positive-weight interval realization. -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 620000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
namespace Diagram.Split

variable {V E Y : Type*} [Fintype E] {H : Diagram V E} (S : H.Split Y)

theorem whole_of_base (conn : H.Whole) : S.diagram.Whole := by
  intro x y P stable
  have trial (e : E) (i : ℕ) (hi : i<(S.path e).length) :
      P (S.vertex (H.src e)) ↔ P (S.path e)[i] := by
    induction i with
    | zero => rw [S.path_start_at]
    | succ i ih =>
      have hi' : i<(S.path e).length := by omega
      have hb : i≤(S.inner e).length := by rw [S.path_length] at hi;omega
      exact (ih hi').trans (stable (S.gapAt e i hb) (mem_univ _))
  let Q : V → Prop := fun u => P (S.vertex u)
  have st : H.Stable univ Q := by
    intro e _
    have hl := trial e ((S.inner e).length+1) (by rw [S.path_length];omega)
    rw [S.path_finish_at] at hl
    exact hl
  have covers (z : Y) : ∃ v, P z ↔ Q v := by
    rcases S.covers z with ⟨v,hv⟩|⟨e,he⟩
    · exact ⟨v,by simp only [Q,hv]⟩
    · obtain ⟨j,hj,hz⟩ := List.mem_iff_getElem.mp he
      have hh := trial e (j+1) (by rw [S.path_length];omega)
      have hm := S.path_middle_at e ⟨j,hj⟩
      exact ⟨H.src e,by simpa only [hm,hz,Q] using hh.symm⟩
  obtain ⟨u,hu⟩ := covers x
  obtain ⟨v,hv⟩ := covers y
  exact hu.trans ((conn u v Q st).trans hv.symm)

#print axioms whole_of_base

end Diagram.Split
end KiwiLean.R412.Routing

/-!
# R412: the unrestricted positive real subdivision objective

There is no bound on the number of inserted vertices and no
rationality or integrality constraint on a length. Distances are
infima over all finite undirected walks, including repeated gaps and
both orientations. A free global factor in both metric inequalities
expresses multiplicative distortion without fixing the scale.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

namespace Diagram

variable {V E X : Type*} (H : Diagram V E)

inductive Weighted (w : E → ℝ) : V → V → ℝ → Prop
  | stay (v : V) : Weighted w v v 0
  | gap (e : E) : Weighted w (H.src e) (H.dst e) (w e)
  | rev {x y : V} {s : ℝ} : Weighted w x y s → Weighted w y x s
  | join {x y z : V} {s t : ℝ} :
      Weighted w x y s → Weighted w y z t → Weighted w x z (s+t)

def realDistance (w : E → ℝ) (x y : V) := sInf {s | H.Weighted w x y s}

def Admits (G : SimpleGraph X) (c : ℝ) : Prop :=
  ∃ (Y : Type) (_ : Fintype Y) (S : H.Split Y) (w : S.Gap → ℝ)
    (send : X ↪ Y) (r : ℝ), 0 < r ∧ (∀ i, 0 < w i) ∧
    ∀ x y, r * gd G x y ≤ S.diagram.realDistance w (send x) (send y) ∧
      S.diagram.realDistance w (send x) (send y) ≤ c * (r * gd G x y)

def optimum (G : SimpleGraph X) := sInf {c | H.Admits G c}

variable {H} {x y : V} {c : ℝ} {G : SimpleGraph X}

theorem Admits.one_le [Nontrivial X] (h : H.Admits G c) (hg : G.Connected) :
    1 ≤ c := by
  obtain ⟨_,_,_,_,_,r,hr,_,h⟩ := h
  obtain ⟨u,v,huv⟩ := exists_pair_ne X
  have ht : 0 < r * gd G u v := mul_pos hr (by unfold gd; exact_mod_cast hg.pos_dist_of_ne huv)
  exact (mul_le_mul_iff_left₀ ht).mp (by rw [one_mul]; exact (h u v).1.trans (h u v).2)

theorem Visits.weighted {S : Finset E} (h : H.Visits S x y) (w : E → ℝ) :
    H.Weighted w x y (∑ e ∈ S, w e) := by
  induction h with
  | stay => rw [sum_empty]; exact .stay _
  | forward e => rw [sum_singleton]; exact .gap e
  | backward e => rw [sum_singleton]; exact .rev (.gap e)
  | join _ _ hd ih ih' => rw [sum_union hd]; exact .join ih ih'

variable {Z : Type*} [MetricSpace Z] {O : Host Z E} {p : V → Z}
    (A : H.Intrinsic O p) {L : ℝ} (hL : 0 < L)
    {w : E → ℝ} (he : ∀ i, w i = L * O.length i)

include A hL he

theorem Intrinsic.weighted_le {t : ℝ} (h : H.Weighted w x y t) :
    L * dist (p x) (p y) ≤ t := by
  induction h with
  | stay => simp
  | gap e =>
    rw [he e, ← A.start e, ← A.finish e]
    apply mul_le_mul_of_nonneg_left _ hL.le
    have hu := lipschitzWith_iff_dist_le_mul.mp (O.lip e) 0 (O.length e)
    simpa only [NNReal.coe_one,one_mul,Real.dist_eq,zero_sub,abs_neg,
      abs_of_nonneg (A.positive e).le] using hu
  | rev _ ih => rwa [dist_comm]
  | @join a b c _ _ _ _ ih ih' =>
    exact (mul_le_mul_of_nonneg_left (dist_triangle (p a) (p b) (p c)) hL.le).trans
      ((mul_add ..).le.trans (add_le_add ih ih'))

theorem Intrinsic.realDistance_eq [Fintype E] [Nonempty E]
    (hc : H.Whole) (x y : V) :
    H.realDistance w x y = L * dist (p x) (p y) := by
  obtain ⟨S,hS,hd⟩ := A.vertex_visits hc x y
  have hw : H.Weighted w x y (L * dist (p x) (p y)) := by
    rw [← hd, mul_sum, ← sum_congr rfl (fun i (_ : i ∈ S) => he i)]
    exact hS.weighted w
  have hb : ∀ t ∈ {s | H.Weighted w x y s}, L * dist (p x) (p y) ≤ t :=
    fun _ h => A.weighted_le hL he h
  exact le_antisymm (csInf_le ⟨_,hb⟩ hw) (le_csInf ⟨_,hw⟩ hb)

omit A hL he in
theorem Weighted.integer {c : E → ℕ} {t : ℝ} (h : H.Weighted (fun e => c e) x y t) :
    ∃ n, Walk (H.net c) x y n ∧ (n:ℝ) = t := by
  induction h with
  | stay => exact ⟨_,.stay _,Nat.cast_zero⟩
  | gap e => exact ⟨_,.step ⟨e,rfl,rfl,rfl⟩,rfl⟩
  | rev _ ih =>
    obtain ⟨n,hn,heq⟩ := ih
    exact ⟨n,.rev hn,heq⟩
  | join _ _ ih ih' =>
    obtain ⟨n,hn,rfl⟩ := ih
    obtain ⟨m,hm,rfl⟩ := ih'
    exact ⟨_,.join hn hm,Nat.cast_add ..⟩

omit A hL he in
theorem integer_eq (c : E → ℕ) (x y : V) :
    H.realDistance (fun e => c e) x y = distance (H.net c) x y := by
  let T := {n | Walk (H.net c) x y n}
  let U := {t | H.Weighted (fun e => c e) x y t}
  have hw {a b : V} {n : ℕ} (h : Walk (H.net c) a b n) :
      H.Weighted (fun e => c e) a b n := by
    induction h with
    | stay => rw [Nat.cast_zero]; exact .stay _
    | step he' =>
      obtain ⟨i,rfl,rfl,rfl⟩ := he'
      exact .gap i
    | rev _ ih => exact .rev ih
    | join _ _ ih ih' => rw [Nat.cast_add]; exact .join ih ih'
  change sInf U = (sInf T:ℕ)
  by_cases h : T.Nonempty
  · have hs : ((sInf T:ℕ):ℝ) ∈ U := hw (Nat.sInf_mem h)
    have hb : ∀ t ∈ U, ((sInf T:ℕ):ℝ) ≤ t := by
      intro t ht
      obtain ⟨n,hn,rfl⟩ := Weighted.integer ht
      exact Nat.cast_le.mpr (Nat.sInf_le (s := T) hn)
    exact le_antisymm (csInf_le ⟨_,hb⟩ hs) (le_csInf ⟨_,hs⟩ hb)
  have he' : U = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro t ht
    obtain ⟨n,hn,_⟩ := Weighted.integer ht
    exact h ⟨n,hn⟩
  rw [he',Set.not_nonempty_iff_eq_empty.mp h,Nat.sInf_empty,Nat.cast_zero,Real.sInf_empty]

#print axioms Admits.one_le
#print axioms Intrinsic.realDistance_eq
#print axioms integer_eq
end Diagram
end KiwiLean.R412.Routing

/-!
# R412: the unrestricted infimum has a bounded successful guess

A line order produces one actual positive subdivision, to bound the
objective from above. A pair of distinct source points bounds every
admissible distortion from below. Neither attainment of the infimum
nor rational approximation of an optimizer is needed.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

variable {V E X : Type} {H : Diagram V E} {G : SimpleGraph X}

private def unbare {Y : Type} (Q : (Line.paper H).Split Y) : H.Split Y where
  vertex := Q.vertex
  inner e := Q.inner ⟨e,0⟩
  simple _ := Q.simple _
  fresh _ := Q.fresh _
  disjoint e f u hu hv :=
    congrArg Sigma.fst (Q.disjoint ⟨e,0⟩ ⟨f,0⟩ u hu hv)
  covers u := by
    rcases Q.covers u with h|⟨⟨e,i⟩,h⟩
    · exact .inl h
    have hi : i = 0 := @Subsingleton.elim (Fin 1) inferInstance _ _
    subst i
    exact .inr ⟨e,h⟩

namespace Diagram

variable [Fintype V] [Nonempty E] [Fintype X]

theorem line_admits (H : Diagram V E) (hg : G.Connected) :
    H.Admits G (2 * Fintype.card X) := by
  obtain ⟨x⟩ := hg.nonempty
  obtain ⟨e⟩ := ‹Nonempty E›
  let l := (univ : Finset X).toList
  have hn : l.Nodup := nodup_toList _
  have hl : ∀ a, a ∈ l := fun a => mem_toList.mpr (mem_univ _)
  obtain ⟨hm,hu,hv⟩ := Greedy.connected_order hg l hn hl
  let m := Greedy.order G.dist l
  let Z := Line.frame H x e G.dist m
  have hh : Line.Valid H G (2 * Fintype.card X) Z := Line.linear H x hg e hm hu hv
  let S := unbare (Line.split H e m hm hu)
  have he : S.tariff Z.fee = Z.net := rfl
  have hp := hh.2.1
  change Positive Z.net at hp
  rw [← he] at hp
  obtain ⟨ℓ,hℓ,hnet⟩ := S.lengths Z.fee hp
  refine ⟨X ⊕ V,inferInstance,S,fun i => ℓ i,⟨Sum.inl,Sum.inl_injective⟩,1,
    zero_lt_one,fun i => Nat.cast_pos.mpr (hℓ i),?_⟩
  intro u v
  rw [integer_eq,hnet,he,one_mul]
  exact hh.2.2.2 u v

theorem bounded_guess [Nontrivial X] (H : Diagram V E) (hg : G.Connected) :
    1 ≤ H.optimum G ∧ H.optimum G ≤ 2 * Fintype.card X ∧
    ∃ D : ℕ, 1 ≤ D ∧ D ≤ 4 * Fintype.card X ∧
      (D : ℝ) ≤ 2 * H.optimum G ∧ ∃ c : ℝ, H.Admits G c ∧ c < D := by
  let A := {c | H.Admits G c}
  have hfit : (2 * Fintype.card X : ℝ) ∈ A := H.line_admits hg
  have hn : A.Nonempty := ⟨_,hfit⟩
  have hl : ∀ c ∈ A, 1 ≤ c := fun _ h => Admits.one_le h hg
  have h1 : 1 ≤ H.optimum G := le_csInf hn hl
  have h2 : H.optimum G ≤ 2 * Fintype.card X := csInf_le ⟨1,hl⟩ hfit
  let D := ⌊H.optimum G⌋₊+1
  have hlt : sInf A < (D : ℝ) := by
    change H.optimum G < ((⌊H.optimum G⌋₊+1:ℕ):ℝ)
    rw [Nat.cast_add,Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have hD : (D : ℝ) ≤ 2 * H.optimum G := by
    have h := Nat.floor_le (show 0 ≤ H.optimum G by linarith)
    unfold D
    push_cast
    linarith
  have ht : D ≤ 4 * Fintype.card X := by
    exact_mod_cast (show (D:ℝ) ≤ 4 * (Fintype.card X:ℝ) by linarith)
  obtain ⟨c,hc,hc'⟩ := exists_lt_of_csInf_lt hn hlt
  exact ⟨h1,h2,D,Nat.succ_pos _,ht,hD,c,hc,hc'⟩

#print axioms line_admits
#print axioms bounded_guess
end Diagram
end KiwiLean.R412.Routing

/-!
# R412: the bounded guess supplies the physical starting data

Rescale by the actual real scale times the chosen integer. The
resulting host is the intrinsic interval graph of the subdivision,
not an ambient space whose shortcuts might break the inverse bound.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 600000
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

namespace Diagram

variable {V E X : Type} [Fintype E] {H : Diagram V E} {G : SimpleGraph X}

structure Scaled (H : Diagram V E) (G : SimpleGraph X) (D : ℕ) where
  Y : Type
  [yFin : Fintype Y]
  S : H.Split Y
  Z : Type
  [space : MetricSpace Z]
  O : Host Z S.Gap
  point : Y → Z
  send : X ↪ Y
  intrinsic : S.diagram.Intrinsic O point
  whole : S.diagram.Whole
  jump : ∀ x y, G.Adj x y → dist (point (send x)) (point (send y)) ≤ 1
  inv : ∀ x y, gd G x y ≤ (D : ℝ) * dist (point (send x)) (point (send y))

attribute [instance] Scaled.yFin Scaled.space

variable [Nontrivial X] [Nonempty E]

theorem Admits.scaled {c : ℝ} (h : H.Admits G c) (hH : H.Whole) (hg : G.Connected)
    {D : ℕ} (hD : c ≤ D) : Nonempty (H.Scaled G D) := by
  have h1 := h.one_le hg
  obtain ⟨Y,yFin,S,w,f,r,hr,hw,hxy⟩ := h
  let _ : Fintype Y := yFin
  let _ : Nonempty S.Gap := ⟨⟨Classical.choice ‹Nonempty E›,0⟩⟩
  have hs := S.whole_of_base hH
  let L := (D : ℝ) * r
  have hl : 0 < L := mul_pos (zero_lt_one.trans_le (h1.trans hD)) hr
  let w' := fun i => w i / L
  let Q := S.diagram.glued w' hs (fun i => div_pos (hw i) hl)
  let _ := Q.metric
  have he : ∀ i, w i = L * Q.chart.length i := by
    intro i
    change w i = L * (w i / L)
    field_simp
  have hm := Q.intrinsic.realDistance_eq hl he hs
  refine ⟨{
    Y := Y
    S := S
    Z := IntervalPoints Y w'
    O := Q.chart
    point := Sum.inl
    send := f
    intrinsic := Q.intrinsic
    whole := hs
    jump := ?_
    inv := ?_ }⟩
  · intro x y he'
    have hupper := (hxy x y).2
    rw [hm,gd_adj he',mul_one] at hupper
    apply (mul_le_mul_iff_right₀ hl).mp
    rw [mul_one]
    exact hupper.trans (mul_le_mul_of_nonneg_right hD hr.le)
  intro x y
  have hlower := (hxy x y).1
  rw [hm] at hlower
  apply (mul_le_mul_iff_right₀ hr).mp
  exact hlower.trans_eq (by unfold L; ring)

theorem optimum_guess [Fintype V] [Fintype X] (hH : H.Whole) (hg : G.Connected) :
    1 ≤ H.optimum G ∧ H.optimum G ≤ 2 * Fintype.card X ∧
    ∃ D : ℕ, 1 ≤ D ∧ D ≤ 4 * Fintype.card X ∧
      (D : ℝ) ≤ 2 * H.optimum G ∧ Nonempty (H.Scaled G D) := by
  obtain ⟨h₁,h₂,D,h₃,h₄,h₅,c,hc,hc'⟩ := H.bounded_guess hg
  exact ⟨h₁,h₂,D,h₃,h₄,h₅,hc.scaled hH hg hc'.le⟩

#print axioms Admits.scaled
#print axioms optimum_guess
end Diagram
end KiwiLean.R412.Routing
