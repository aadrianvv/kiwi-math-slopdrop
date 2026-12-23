import KiwiLean.R412.SearchTerminalPhysicalLocate
import KiwiLean.R412.SearchTerminalDisplayBridge

/-! Exact original Accepted.candidate from physical finite chart,
read report scores, and the measured local-coordinate calculation. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
namespace KiwiLean.R412.BitWork
open Perturbation Perturbation.Exact Routing.Diagram.Search.StaticMeter
open scoped Classical
variable {n a e v f j l M m k : ℕ}

private theorem same_some {A : Type} {p q : Option A} (h : ∀ t,p=some t ↔ q=some t) : p=q := by
  cases p with
  | none=>cases q with
    | none=>rfl
    | some t=>exact ((h t).mpr rfl)
  | some t=>exact ((h t).mp rfl).symm

private theorem nested_some {A : Type} (P Q : Prop) [Decidable P] [Decidable Q] (p t : A) :
    (if P then if Q then some p else none else none)=some t ↔ P∧Q∧p=t := by
  by_cases h:P <;> by_cases q:Q <;> simp [h,q]

theorem terminalCandidate_exact (s : Accepted (Fin n) (Fin e) M m l k)
    (ports : Fin e→Fin n→Bool) (F : FormCells (Fin e) v f j)
    (tag : Fin n→Bool) (x : Fin n)
    (Q : CutTape v f j) (z : Fin f→Fraction×ℕ) (tagbit : Bool×ℕ)
    (port : Fin e→Bool×ℕ) (base : Fin e) (reverse : Bool×ℕ) (shift nominal : Fraction×ℕ)
    (hc : ∀ i,CertifiedTape (Q.cost i).1) (hz : ∀ i,CertifiedTape (z i).1)
    (hs : CertifiedTape shift.1) (hn : CertifiedTape nominal.1)
    (hQ : Q.mathCuts=(PanelForms.interpret (thawForm F) tag).cuts s.report.S)
    (ho : Q.root=(PanelForms.interpret (thawForm F) tag).root)
    (hl : Q.leaf=(PanelForms.interpret (thawForm F) tag).leaf)
    (hg : Q.focus=(PanelForms.interpret (thawForm F) tag).g)
    (ha : Q.aa=(PanelForms.interpret (thawForm F) tag).a)
    (hb : Q.bb=(PanelForms.interpret (thawForm F) tag).b)
    (hu : Q.u=(PanelForms.interpret (thawForm F) tag).u)
    (hr : ∀ i,(z i).1.read=((PanelForms.interpret (thawForm F) tag).channels s.report.S).scores s.report.d s.colors x s.grid i)
    (ht : tagbit.1=tag x)
    (hport : ∀ i,(port i).1=ports i x)
    (hbase : base=(PanelForms.interpret (thawForm F) tag).base (PanelForms.interpret (thawForm F) tag).g)
    (hrev : reverse.1=(PanelForms.interpret (thawForm F) tag).reverse (PanelForms.interpret (thawForm F) tag).g)
    (hshift : shift.1.read=(PanelForms.interpret (thawForm F) tag).shift s.report.S (PanelForms.interpret (thawForm F) tag).g)
    (hnom : nominal.1.read=s.report.S.amp*s.report.S.score base x) :
    (terminalCandidate Q z tagbit port base reverse shift nominal).1.map Fraction.read=
      s.candidate ports (fun _ : Unit=>PanelForms.interpret (thawForm F) tag) x () := by
  apply same_some
  intro t
  rw [terminalCandidate_read Q z tagbit port base reverse shift nominal hc hz hs hn,nested_some,Accepted.candidate_iff,classify_iff]
  dsimp only
  constructor
  · rintro ⟨⟨ht',ho'⟩,hp',he⟩
    refine ⟨⟨?_,?_,?_⟩,?_⟩
    · change tag x=true
      exact ht ▸ ht'
    · rw [hQ,ho,hl,hg,ha,hb] at ho'
      have H : (fun i=>(z i).1.read)=((PanelForms.interpret (thawForm F) tag).channels s.report.S).scores s.report.d s.colors x s.grid:=funext hr
      rw [H] at ho'
      exact ho'
    · rw [hQ,ho,hl,ha,hb,hu,hg] at he
      have H : (fun i=>(z i).1.read)=((PanelForms.interpret (thawForm F) tag).channels s.report.S).scores s.report.d s.colors x s.grid:=funext hr
      rw [H] at he
      exact he
    · unfold Name.incident Name.global Name.sign
      rw [←he]
      simpa only [hport,hbase,hrev,hQ,ho,hl,hg,ha,hb,hu,hr,hshift,hnom] using hp'
  · rintro ⟨⟨ht',ho',he⟩,hp'⟩
    have H : Q.mathCuts.point Q.root Q.leaf Q.aa Q.bb (fun i=>(z i).1.read) (Q.u Q.focus)=t:=by
      rw [hQ,ho,hl,ha,hb,hu,hg]
      have H : (fun i=>(z i).1.read)=((PanelForms.interpret (thawForm F) tag).channels s.report.S).scores s.report.d s.colors x s.grid:=funext hr
      rw [H];exact he
    refine ⟨⟨?_,?_⟩,?_,H⟩
    · exact ht.symm ▸ ht'
    · rw [hQ,ho,hl,hg,ha,hb]
      have H : (fun i=>(z i).1.read)=((PanelForms.interpret (thawForm F) tag).channels s.report.S).scores s.report.d s.colors x s.grid:=funext hr
      rw [H];exact ho'
    · rw [H]
      unfold Name.incident Name.global Name.sign at hp'
      simpa only [hport,hbase,hrev,hshift,hnom] using hp'

#print axioms terminalCandidate_exact
end KiwiLean.R412.BitWork
