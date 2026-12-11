import KiwiLean.WordTrees.Wave53_1Anchors

namespace KiwiLean.Wave53_1
variable {A X : Type*}

abbrev Ports (A : Type*) (w : List Bool) := A × Fin (w.length+1)
abbrev Steps (A : Type*) (w : List Bool) := A × Fin w.length

def inPort {w : List Bool} (e : Steps A w) : Ports A w := (e.1,e.2.castSucc)
def outPort {w : List Bool} (e : Steps A w) : Ports A w := (e.1,e.2.succ)
def edgeLetter {w : List Bool} (e : Steps A w) : Bool := w.get e.2

def trace (a : A → X) (B : Automaton X) (w : List Bool) (p : Ports A w) : X :=
  follow B (w.take p.2.val) (a p.1)

@[simp] theorem trace_start (a : A → X) (B : Automaton X) (w : List Bool) (i : A) :
    trace a B w (i,0)=a i := by simp [trace]

@[simp] theorem trace_last (a : A → X) (B : Automaton X) (w : List Bool) (i : A) :
    trace a B w (i,Fin.last w.length)=follow B w (a i) := by simp [trace]

theorem trace_step (a : A → X) (B : Automaton X) {w : List Bool} (p : Steps A w) :
    B (edgeLetter p) (trace a B w (inPort p))=trace a B w (outPort p) := by
  have e := List.take_succ_eq_append_getElem (l:=w) p.2.isLt
  simp only [trace,inPort,outPort,Fin.val_castSucc,Fin.val_succ,e,follow_append,
    follow_cons,follow_nil]
  rfl

theorem trace_unique (a : A → X) (B : Automaton X) (w : List Bool) (z : Ports A w → X)
    (hStart : ∀ i,z (i,0)=a i)
    (hStep : ∀ e,B (edgeLetter e) (z (inPort e))=z (outPort e)) :
    z=trace a B w := by
  funext p
  rcases p with ⟨i,t⟩
  generalize h : t.val=n
  induction n generalizing t with
  | zero =>
    have ht : t=0 := Fin.ext h
    subst t
    rw [hStart,trace_start]
  | succ n ih =>
    let k : Fin w.length := ⟨n,by have := t.isLt; omega⟩
    have ht : t=k.succ := Fin.ext h
    have hh : z (inPort (i,k))=trace a B w (inPort (i,k)) := ih k.castSucc rfl
    rw [ht]
    change z (i,k.succ)=trace a B w (i,k.succ)
    have hZ := hStep (i,k)
    have hTrace := trace_step a B (i,k)
    rw [hh] at hZ
    exact hZ.symm.trans hTrace

theorem transition_equiv_trace (a : A → X) (τ : A → A) (B : Automaton X) (w : List Bool)
    (z : Ports A w → X) (hStart : ∀ i,z (i,0)=a i)
    (hEnd : ∀ i,z (i,Fin.last w.length)=a (τ i)) :
    (∀ e,B (edgeLetter e) (z (inPort e))=z (outPort e)) ↔
      z=trace a B w ∧ ∀ i,follow B w (a i)=a (τ i) := by
  constructor
  · intro hz
    have he := trace_unique a B w z hStart hz
    exact ⟨he,fun i => by simpa [he] using hEnd i⟩
  · rintro ⟨rfl,_⟩
    exact trace_step a B

#print axioms transition_equiv_trace
end KiwiLean.Wave53_1
