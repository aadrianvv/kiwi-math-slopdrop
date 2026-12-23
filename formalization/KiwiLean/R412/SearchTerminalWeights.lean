import KiwiLean.R412.SearchTerminalCuts
import KiwiLean.R412.SearchTerminalPermit
import KiwiLean.R412.RationalBuckets

/-! The exact guard weights used in Menu.bins. Every actual active
label is tested against its actual finite point-set diameter (max
one, including empty sets), half-open dyadic band, and designated
source vertex. No guessed density or reused colour load. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace KiwiLean.R412.BitWork
open Perturbation.Exact Bump.Exact
open scoped Classical
variable {n a : ℕ}

def diameterScan (d : Fin n→Fin n→Fraction×ℕ) (point : Fin n→Bool×ℕ) :
    List (Fin n×Fin n)→Fraction×ℕ
  | []=>(bitsOf 1,1)
  | (x,y)::r=>
    let a:=point x
    let b:=point y
    let p:=d x y
    let q:=diameterScan d point r
    let v:=maxTape p.1 q.1
    (if a.1&&b.1 then v.1 else q.1,a.2+b.2+p.2+q.2+v.2+4)

theorem diameterScan_spec (d : Fin n→Fin n→Fraction×ℕ) (point : Fin n→Bool×ℕ)
    (hd : ∀ x y,CertifiedTape (d x y).1) (r : List (Fin n×Fin n)) :
    CertifiedTape (diameterScan d point r).1 ∧
    ∀ q : ℚ,(diameterScan d point r).1.read≤q ↔
      1≤q ∧ ∀ p∈r,(point p.1).1=true→(point p.2).1=true→(d p.1 p.2).1.read≤q := by
  induction r with
  | nil=>simp [diameterScan,certified_bits,bitsOf_read]
  | cons p r ih=>
    obtain ⟨x,y⟩:=p
    obtain ⟨H,R⟩:=ih
    unfold diameterScan
    dsimp only
    by_cases h : (point x).1=true ∧ (point y).1=true
    · simp only [Bool.and_eq_true,h,true_and,ite_true]
      refine ⟨maxTape_cert (hd x y) H,?_⟩
      intro q
      rw [maxTape_read (hd x y).1 H.1,max_le_iff,R]
      simp [h, and_left_comm]
    · have h' : (point x).1=false ∨ (point y).1=false := by
        cases e:(point x).1 <;> cases f:(point y).1 <;> simp_all
      have E : ((point x).1&&(point y).1)=false := by cases h' with
        | inl E=>simp [E]
        | inr E=>simp [E]
      simp only [E,Bool.false_eq_true,ite_false]
      refine ⟨H,?_⟩
      intro q
      rw [R]
      rcases h' with h'|h' <;> simp [h']

def terminalDiameter (d : Fin n→Fin n→Fraction×ℕ) (point : Fin n→Bool×ℕ) :=
  diameterScan d point ((List.finRange n) ×ˢ (List.finRange n))

theorem terminalDiameter_read (d : Fin n→Fin n→Fraction×ℕ) (point : Fin n→Bool×ℕ)
    (hd : ∀ x y,CertifiedTape (d x y).1) :
    CertifiedTape (terminalDiameter d point).1 ∧
    (terminalDiameter d point).1.read=diameter (fun x y=>(d x y).1.read) (Finset.univ.filter fun x=>(point x).1=true) := by
  let U:=Finset.univ.filter fun x=>(point x).1=true
  obtain ⟨H,R⟩:=diameterScan_spec d point hd ((List.finRange n) ×ˢ (List.finRange n))
  have A (q : ℚ) : diameter (fun x y=>(d x y).1.read) U≤q ↔
      1≤q ∧ ∀ p : Fin n×Fin n,(point p.1).1=true→(point p.2).1=true→(d p.1 p.2).1.read≤q := by
    unfold diameter
    rw [max_le_iff]
    split
    · next hu=>rw [Finset.sup'_le_iff];simp [U]
    · next hu=>
      have no (p : Fin n×Fin n) (h₁ : (point p.1).1=true) (h₂ : (point p.2).1=true) : False :=
        hu ⟨p,by simp [U,h₁,h₂]⟩
      constructor
      · intro H;exact ⟨H.1,fun p h₁ h₂=>(no p h₁ h₂).elim⟩
      · intro H;exact ⟨H.1,by linarith [H.1]⟩
  have B (q : ℚ) : (terminalDiameter d point).1.read≤q ↔
      diameter (fun x y=>(d x y).1.read) U≤q := by
    rw [A,terminalDiameter,R]
    simp
  exact ⟨H,le_antisymm ((B _).mpr le_rfl) ((B _).mp le_rfl)⟩

def bandDecision (p width : Fraction×ℕ) (active : Bool×ℕ) (label : Fin n×ℕ) (x : Fin n) : Bool×ℕ :=
  let r:=timesPaid (bitsOf 2,1) width
  let a:=paidLE width p
  let b:=paidLE r p
  (active.1&&decide (label.1=x)&&a.1&&(!b.1),a.2+b.2+active.2+label.2+n+5)

theorem bandDecision_read (p width : Fraction×ℕ) (active : Bool×ℕ) (label : Fin n×ℕ) (x : Fin n)
    (hp : CertifiedTape p.1) (hw : CertifiedTape width.1) :
    (bandDecision p width active label x).1=true ↔
      active.1=true ∧ label.1=x ∧ p.1.read∈Set.Ico width.1.read (2*width.1.read) := by
  let r:=timesPaid (bitsOf 2,1) width
  have T:=paidLE_read (p:=width) (q:=p) hw.1 hp.1
  have R:=paidLE_read (p:=r) (q:=p) (timesPaid_cert ..).1 hp.1
  have E : r.1.read=2*width.1.read:=by rw [show r.1.read=(timesPaid (bitsOf 2,1) width).1.read from rfl,timesPaid_read,bitsOf_read]
  rw [E] at R
  have F : (paidLE r p).1=false ↔ p.1.read<2*width.1.read := by
    constructor
    · intro H
      exact lt_of_not_ge (fun h=>by have E:=R.mpr h;simp [H] at E)
    · intro h
      cases H:(paidLE r p).1
      · rfl
      · exact (not_le_of_gt h (R.mp H)).elim
  change (active.1&&decide (label.1=x)&&(paidLE width p).1&&(!(paidLE r p).1))=true ↔ _
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',Set.mem_Ico,T,F]
  tauto

def labelBand (d : Fin n→Fin n→Fraction×ℕ) (point : Fin a→Fin n→Bool×ℕ)
    (active : Fin a→Bool×ℕ) (label : Fin a→Fin n×ℕ) (width : Fraction×ℕ) (x : Fin n) (i : Fin a) : Bool×ℕ :=
  bandDecision (terminalDiameter d (point i)) width (active i) (label i) x

theorem labelBand_read (d : Fin n→Fin n→Fraction×ℕ) (point : Fin a→Fin n→Bool×ℕ)
    (active : Fin a→Bool×ℕ) (label : Fin a→Fin n×ℕ) (width : Fraction×ℕ) (x : Fin n) (i : Fin a)
    (hd : ∀ x y,CertifiedTape (d x y).1) (hw : CertifiedTape width.1) :
    (labelBand d point active label width x i).1=true ↔
      (active i).1=true ∧ (label i).1=x ∧
      diameter (fun x y=>(d x y).1.read) (Finset.univ.filter fun p=>(point i p).1=true) ∈
        Set.Ico width.1.read (2*width.1.read) := by
  have P:=terminalDiameter_read d (point i) hd
  unfold labelBand
  rw [bandDecision_read _ _ _ _ _ P.1 hw,P.2]

def terminalWeight (d : Fin n→Fin n→Fraction×ℕ) (point : Fin a→Fin n→Bool×ℕ)
    (active : Fin a→Bool×ℕ) (label : Fin a→Fin n×ℕ) (width : Fraction×ℕ)
    (mass : Fin a→Fraction×ℕ) (x : Fin n) :=
  crowdedSum mass (labelBand d point active label width x)

theorem terminalWeight_read (B : Weights (Fin a) (Fin n)) (z : Fin a→Fin n)
    (d : Fin n→Fin n→Fraction×ℕ) (point : Fin a→Fin n→Bool×ℕ)
    (active : Fin a→Bool×ℕ) (label : Fin a→Fin n×ℕ) (width : Fraction×ℕ)
    (mass : Fin a→Fraction×ℕ) (x : Fin n)
    (hd : ∀ x y,CertifiedTape (d x y).1) (hw : CertifiedTape width.1)
    (hm : ∀ i,CertifiedTape (mass i).1) (rMass : ∀ i,(mass i).1.read=B.mass i)
    (ha : ∀ i,(active i).1=true↔i∈B.labels) (hp : ∀ i x,(point i x).1=true↔x∈B.points i)
    (hz : ∀ i,(label i).1=z i) :
    CertifiedTape (terminalWeight d point active label width mass x).1 ∧
    (terminalWeight d point active label width mass x).1.read=
      weight B z (fun x y=>(d x y).1.read) width.1.read x := by
  obtain ⟨H,E⟩:=crowdedSum_spec mass (labelBand d point active label width x) hm
  refine ⟨H,E.trans ?_⟩
  have P (i : Fin a) : (Finset.univ.filter fun p=>(point i p).1=true)=B.points i:=by ext y;simp [hp]
  unfold weight
  have E' : (B.labels.filter (fun i=>diameter (fun x y=>(d x y).1.read) (B.points i) ∈ Set.Ico width.1.read (2*width.1.read))).filter (fun i=>z i=x)=
      Finset.univ.filter (fun i=>(labelBand d point active label width x i).1=true) := by
    ext i
    simp [labelBand_read d point active label width x i hd hw,ha,hz,P,and_left_comm,and_comm]
  rw [E',Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  rw [rMass]

#print axioms terminalDiameter_read
#print axioms terminalWeight_read
end KiwiLean.R412.BitWork
