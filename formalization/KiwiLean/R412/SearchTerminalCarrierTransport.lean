import KiwiLean.R412.GuardNames
import KiwiLean.R412.RationalGrid
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Transport only the global source and base-edge names. Private chart
vertices, leaves and cuts stay literally identical. The paint and slot
equivalences preserve the shared random word, not just its distribution. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 3072
namespace KiwiLean.R412.Perturbation.Exact.Carrier
open Finset Bump.Exact Shifts.Exact
variable {X X' E E' : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
  [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']
variable (i : X≃X') (j : E≃E')
variable {l M k : ℕ}

def sig (S : Signals X E) : Signals X' E' :=
  ⟨fun e x=>S.score (j.symm e) (i.symm x),S.length∘j.symm,
   fun e=>(S.forbidden (j.symm e)).map i.toEmbedding,S.amp,S.longer⟩
def metric (d : X→X→ℚ) : X'→X'→ℚ := fun x y=>d (i.symm x) (i.symm y)
def paint (c : Paint X l M) : Paint X' l M := fun l m x=>i (c l m (i.symm x))
def slot : Slots X E l M≃Slots X' E' l M :=
  j.prodCongr ((Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr i))
def grid (σ : Slots X E l M→Fin k) := σ∘(slot (l:=l) (M:=M) i j).symm

def name (A : Name X E) : Name X' E' where
  V:=A.V
  F:=A.F
  K:=A.K
  side:=A.side
  u:=A.u
  v:=A.v
  base:=j∘A.base
  reverse:=A.reverse
  back:=A.back
  front:=A.front
  root:=A.root
  leaf:=A.leaf
  tag:=A.tag∘i.symm
  g:=A.g
  a:=A.a
  b:=A.b

theorem name_cuts (A : Name X E) (S : Signals X E) :
    (name i j A).cuts (sig i j S)=A.cuts S := by
  unfold Name.cuts
  congr 1
  funext e
  simp [Name.left,Name.right,Name.margin,Name.scaled,sig,name,Function.comp_def]

theorem name_shift (A : Name X E) (S : Signals X E) (e : A.F) :
    (name i j A).shift (sig i j S) e=A.shift S e := by
  simp [Name.shift,Name.left,Name.margin,Name.scaled,sig,name,Function.comp_def]

theorem wallQ_map (d : X→X→ℚ) (F : Finset X) (H : ℚ) (x : X) :
    wallQ (metric i d) (F.map i.toEmbedding) H (i x)=wallQ d F H x := by
  by_cases h:F.Nonempty
  · have h':(F.map i.toEmbedding).Nonempty:=h.map
    rw [wallQ,dite_eq_left h',wallQ,dite_eq_left h]
    congr 1
    apply le_antisymm
    · obtain ⟨q,hq,E⟩:=F.exists_mem_eq_inf' h (d x)
      rw [E]
      have Q : i q∈F.map i.toEmbedding:=mem_map.mpr ⟨q,hq,rfl⟩
      have B:=Finset.inf'_le (f:=metric i d (i x)) Q
      exact B.trans_eq (by simp [metric])
    · apply Finset.le_inf'
      intro y hy
      obtain ⟨q,hq,rfl⟩:=Finset.mem_map.mp hy
      change F.inf' h (d x)≤d (i.symm (i x)) (i.symm (i.toEmbedding q))
      rw [Equiv.symm_apply_apply,show i.toEmbedding q=i q from rfl,Equiv.symm_apply_apply]
      exact Finset.inf'_le (d x) hq
  · have h':¬(F.map i.toEmbedding).Nonempty:=by simpa using h
    simp [wallQ,h,h']

theorem fence_map (A : Name X E) (S : Signals X E) (c : Paint X l M)
    (e : A.F) (s : Slots X E l M) :
    (univ.filter (fun z=>paint i c s.2.1 s.2.2.1 z = i s.2.2.2))ᶜ ∪
      ((name i j A).channels (sig i j S)).forbidden e =
    (((univ.filter (fun z=>c s.2.1 s.2.2.1 z=s.2.2.2))ᶜ) ∪ (A.channels S).forbidden e).map i.toEmbedding := by
  ext x
  obtain ⟨x,rfl⟩:=i.surjective x
  simp [paint,Name.channels,name,sig,Function.comp_def]

theorem name_multiplier (A : Name X E) (S : Signals X E) (d : X→X→ℚ) (c : Paint X l M)
    (x : X) (e : A.F) (s : Slots X E l M) :
    ((name i j A).channels (sig i j S)).multiplier (metric i d) (paint i c) (i x) e (slot i j s)=
    (A.channels S).multiplier d c x e s := by
  unfold Channels.multiplier
  have E : (slot i j s).1=((name i j A).channels (sig i j S)).base e ↔ s.1=(A.channels S).base e:=by
    simp [slot,Name.channels,name,Function.comp_def]
  by_cases h : s.1=(A.channels S).base e
  · rw [ite_eq_left (E.mpr h),ite_eq_left h]
    have F:=fence_map i j A S c e s
    have H:=wallQ_map i d (((univ.filter (fun z=>c s.2.1 s.2.2.1 z=s.2.2.2))ᶜ) ∪ (A.channels S).forbidden e)
      (resolution s.2.1 / (8*M)) x
    change wallQ (metric i d) ((univ.filter (fun z=>paint i c s.2.1 s.2.2.1 z = i s.2.2.2))ᶜ ∪
      ((name i j A).channels (sig i j S)).forbidden e) _ _ = _
    rw [F]
    exact H
  · rw [ite_eq_right (fun H=>h (E.mp H)),ite_eq_right h]

theorem name_scores (A : Name X E) (S : Signals X E) (d : X→X→ℚ) (c : Paint X l M)
    (σ : Slots X E l M→Fin k) (x : X) (e : A.F) :
    ((name i j A).channels (sig i j S)).scores (metric i d) (paint i c) (i x) (grid i j σ) e=
      (A.channels S).scores d c x σ e := by
  have H : ((name i j A).channels (sig i j S)).initial (i x) e=(A.channels S).initial x e:=by
    change (name i j A).shift (sig i j S) e + _ = A.shift S e + _
    rw [name_shift]
    by_cases h:A.reverse e=true <;> simp [sig,name,Name.sign,Function.comp_def,h]
  have N : ((name i j A).channels (sig i j S)).noise (metric i d) (paint i c) (i x) (grid i j σ) e=
      (A.channels S).noise d c x σ e := by
    unfold Channels.noise
    symm
    apply Fintype.sum_equiv (slot i j)
    intro s
    rw [name_multiplier]
    simp [grid]
  simp only [Channels.scores,H,N]
  rfl

theorem name_shield (A : Name X E) (S : Signals X E) (d : X→X→ℚ) (aux : Finset X) (C : ℚ) (x : X) :
    (name i j A).shield (sig i j S) (aux.map i.toEmbedding) C (metric i d) (i x)=A.shield S aux C d x := by
  apply Bool.eq_iff_iff.mpr
  simp only [Name.shield,Bool.and_eq_true,decide_eq_true_iff,name,sig,Function.comp_def,Equiv.symm_apply_apply]
  apply and_congr Iff.rfl
  constructor
  · intro H y hy
    obtain ⟨u,hu,hu'⟩:=H (i y) (by exact mem_map.mpr ⟨y,hy,rfl⟩)
    obtain ⟨u,hu,he⟩:=mem_map.mp hu
    have E : i u= _ := he
    exact ⟨u,hu,by rw [←E] at hu';simpa [metric] using hu'⟩
  · intro H y hy
    obtain ⟨q,hq,E⟩:=mem_map.mp hy
    have E' : i q=y:=E
    obtain ⟨u,hu,h⟩:=H q hq
    refine ⟨i u,mem_map.mpr ⟨u,hu,rfl⟩,?_⟩
    rw [←E']
    simpa [metric] using h

theorem name_sharing (A : Name X E) (S : Signals X E) (d : X→X→ℚ) (c : Paint X l M)
    (σ : Slots X E l M→Fin k) (aux : Finset X) (C r : ℚ) (x y : X) :
    (name i j A).sharingSafe (sig i j S) (aux.map i.toEmbedding) C (metric i d) (paint i c) r (grid i j σ) (i x) (i y)=
      A.sharingSafe S aux C d c r σ x y := by
  have H (u : X) : ((name i j A).channels (sig i j S)).scores (metric i d) (paint i c) (i u) (grid i j σ)=
      (A.channels S).scores d c u σ:=funext (name_scores i j A S d c σ u)
  unfold Name.sharingSafe Cuts.sharing Cuts.eligible Cuts.slot
  simp only [name_cuts,name_shield]
  rw [H x,H y]
  rfl

#print axioms name_scores
#print axioms name_sharing
end KiwiLean.R412.Perturbation.Exact.Carrier
