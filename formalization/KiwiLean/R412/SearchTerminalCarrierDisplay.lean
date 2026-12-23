import KiwiLean.R412.SearchTerminalCarrierTransport
import KiwiLean.R412.RationalTemporary

/-! The selected original candidate, first matching name, and nominal
junction coordinates all survive global ordinal renaming exactly. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 3072
namespace KiwiLean.R412.Perturbation.Exact.Carrier
open Bump.Exact
variable {X X' E E' A : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
  [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']
variable (i : X≃X') (j : E≃E')
variable {l M m k : ℕ}

def report (r : Report X E M m) : Report X' E' M m :=
  ⟨r.y,⟨i r.tower.fallback,fun l m x=>i (r.tower.color l m (i.symm x)),fun l x=>r.tower.padded l (i.symm x)⟩,
    r.charge,metric i r.d,sig i j r.S⟩

def accepted (s : Accepted X E M m l k) : Accepted X' E' M m l k :=
  ⟨report i j s.report,paint i s.colors,grid i j s.grid⟩

def ports (p : E→X→Bool) : E'→X'→Bool := fun e x=>p (j.symm e) (i.symm x)

theorem name_classify (Z : Name X E) (S : Signals X E) (d : X→X→ℚ)
    (c : Paint X l M) (σ : Slots X E l M→Fin k) (x : X) :
    (name i j Z).classify (sig i j S) (metric i d) (paint i c) (grid i j σ) (i x)=
       Z.classify S d c σ x := by
  unfold Name.classify
  dsimp only
  rw [name_cuts]
  have H : ((name i j Z).channels (sig i j S)).scores (metric i d) (paint i c) (i x) (grid i j σ)=
      (Z.channels S).scores d c x σ:=funext (name_scores i j Z S d c σ x)
  rw [H]
  simp [name,Function.comp_def]
  rfl

theorem name_global (Z : Name X E) (S : Signals X E) (t : ℚ) :
    (name i j Z).global (sig i j S) t=Z.global S t := by
  unfold Name.global
  change Z.sign Z.g*(t-(name i j Z).shift (sig i j S) Z.g)=_
  rw [name_shift]

theorem port_exists (p : E→X→Bool) (x : X) :
    (∃ e,ports i j p e (i x)=true) ↔ ∃ e,p e x=true := by
  constructor
  · rintro ⟨e,h⟩
    exact ⟨j.symm e,by simpa [ports] using h⟩
  · rintro ⟨e,h⟩
    exact ⟨j e,by simpa [ports] using h⟩

theorem name_incident (Z : Name X E) (S : Signals X E) (p : E→X→Bool) (x : X) (t : ℚ) :
    (name i j Z).incident (sig i j S) (ports i j p) (i x) t ↔ Z.incident S p x t := by
  unfold Name.incident
  rw [port_exists,name_global]
  simp [ports,sig,name,Function.comp_def]

theorem candidate (s : Accepted X E M m l k) (p : E→X→Bool) (N : A→Name X E) (x : X) (a : A) :
    (accepted i j s).candidate (ports i j p) (name i j∘N) (i x) a=s.candidate p N x a := by
  apply Option.ext
  intro t
  rw [Accepted.candidate_iff,Accepted.candidate_iff]
  change ((name i j (N a)).classify (sig i j s.report.S) (metric i s.report.d) (paint i s.colors) (grid i j s.grid) (i x)=some t ∧
    (name i j (N a)).incident (sig i j s.report.S) (ports i j p) (i x) t) ↔ _
  rw [name_classify,name_incident]

theorem locate (s : Accepted X E M m l k) (p : E→X→Bool) (N : A→Name X E) (x : X) (r : List A) :
    (accepted i j s).locate (ports i j p) (name i j∘N) (i x) r=s.locate p N x r := by
  induction r with
  | nil=>rfl
  | cons a r ih=>
    rw [Accepted.locate,Accepted.locate,candidate]
    cases (s.candidate p N x a) <;> simp [ih]

def display (Z : Display X E) : Display X' E' :=
  ⟨ports i j Z.onEdge,fun e x=>Z.pos (j.symm e) (i.symm x),Z.length∘j.symm⟩

theorem accepted_display (s : Accepted X E M m l k) (p : E→X→Bool) (N : A→Name X E) (r : List A) :
    (accepted i j s).display (ports i j p) (name i j∘N) r=display i j (s.display p N r) := by
  unfold Accepted.display display
  congr 1
  · funext e x
    obtain ⟨e,rfl⟩:=j.surjective e
    obtain ⟨x,rfl⟩:=i.surjective x
    have H : (∃ g : E',p (j.symm g) x=true) ↔ ∃ g : E,p g x=true := by
      constructor
      · rintro ⟨g,h⟩;exact ⟨j.symm g,h⟩
      · rintro ⟨g,h⟩;exact ⟨j g,by simpa using h⟩
    simp only [ports,Equiv.symm_apply_apply,locate]
    by_cases h : ∃ g : E,p g x=true
    · rw [ite_eq_left (H.mpr h),ite_eq_left h]
    · rw [ite_eq_right (fun k=>h (H.mp k)),ite_eq_right h]
      cases s.locate p N x r <;> simp [name,Function.comp_def]
  · funext e x
    obtain ⟨e,rfl⟩:=j.surjective e
    obtain ⟨x,rfl⟩:=i.surjective x
    simp only [Equiv.symm_apply_apply,port_exists,locate]
    split
    · simp [accepted,report,sig]
    · cases s.locate p N x r <;> simp [accepted,report,name_global]

#print axioms candidate
#print axioms accepted_display
end KiwiLean.R412.Perturbation.Exact.Carrier
