import KiwiLean.R412.SearchTapeChosenCoords
import KiwiLean.R412.SearchTapeAbsGap

/-! The terminal directional maximum is over the actual optional selected
slots. Its distinguished aggregate slot is present even when no individual
slot survives, and is not an empty-set fallback. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
variable {X I α:Type} {n:ℕ}

def netPeak (f:α→X→Fraction×ℕ) (sel:List α) (norm:Fraction) (left x y:X) :=
  let a:=absoluteGap (netNone f sel norm left x) (netNone f sel norm left y)
  let b:=gather (fun i=>absoluteGap (f i x) (f i y)) sel
  let t:=compete true a.1 b.1
  (t.1,a.2+b.2+t.2+4)

theorem netPeak_read (Q:Bump.Exact.Strip X n) (B:Bump.Exact.Weights I X) (s ε K:ℚ)
    (f:Fin (n+1)→X→Fraction×ℕ) (sel:List (Fin (n+1))) (norm:Fraction) (x y:X)
    (nd:sel.Nodup) (eq:sel.toFinset=Q.chosen ε) (N:norm.read=Q.norm)
    (F:∀i∈sel,∀z,(f i z).1.valid ∧ (f i z).1.read=Q.beta B s ε K i z) :
    (netPeak f sel norm Q.left x y).1.valid ∧ (netPeak f sel norm Q.left x y).1.read=Q.peak B s ε K x y := by
  let S:=Q.chosen ε
  let c (o:Option S):=|Q.coord B s ε K S o x-Q.coord B s ε K S o y|
  let d (i:Fin (n+1)):=absoluteGap (f i x) (f i y)
  let get (x:X):=netNone f sel norm Q.left x
  let a:=absoluteGap (get x) (get y);let vs:=(gather d sel).1
  have E (z) := netNone_spec Q B s ε K f sel norm z nd eq N F
  have h:=absoluteGap_spec (get x) (get y) (E x).1.1 (E y).1.1
  have z:a.1.read=c none := by rw [show a.1.read=|(get x).1.read-(get y).1.read| from h.2,(E x).2,(E y).2]
  have V (t) (ht:t∈vs) : ∃i: S,t=(d i.val).1 ∧ t.valid ∧ t.read=c (some i) := by
    rw [show vs=sel.map _ from gather_rows ..,List.mem_map] at ht
    obtain ⟨i,hi,rfl⟩:=ht
    let j:S:=⟨i,by change i∈Q.chosen ε;rw [←eq];exact List.mem_toFinset.mpr hi⟩
    obtain ⟨U,L⟩:=absoluteGap_spec (f i x) (f i y) (F i hi x).1 (F i hi y).1
    exact ⟨j,rfl,U,L.trans (by rw [(F i hi x).2,(F i hi y).2];rfl)⟩
  let p:=compete true a.1 vs
  obtain ⟨hp,upper⟩:=compete_attains true a.1 vs h.1 (fun t ht=>(V t ht).choose_spec.2.1)
  have attained : ∃j:Option S,p.1.valid ∧ p.1.read=c j := by
    rcases List.mem_cons.mp hp with u|u
    · exact ⟨none,u ▸ h.1,u ▸ z⟩
    obtain ⟨i,_,U,T⟩:=V _ u;exact ⟨some i,U,T⟩
  obtain ⟨j,hv,jv⟩:=attained
  refine ⟨hv,le_antisymm ?_ ?_⟩
  · change p.1.read≤Finset.univ.sup' Finset.univ_nonempty c
    rw [jv];exact Finset.le_sup' c (Finset.mem_univ _)
  change Finset.univ.sup' Finset.univ_nonempty c≤p.1.read
  apply Finset.sup'_le;intro i _
  cases i with
  | none=>rw [←z];exact upper a.1 List.mem_cons_self
  | some i=>
    have h':i.val∈sel:=List.mem_toFinset.mp (eq ▸ i.property)
    have H:(d i.val).1∈vs := by rw [show vs=sel.map _ from gather_rows ..];exact List.mem_map.mpr ⟨_,h',rfl⟩
    have r:=(absoluteGap_spec (f i.val x) (f i.val y) (F _ h' x).1 (F _ h' y).1).2
    have e:(d i.val).1.read=c (some i) := r.trans (by rw [(F _ h' x).2,(F _ h' y).2];rfl)
    rw [←e];exact upper _ (List.mem_cons_of_mem _ H)


#print axioms netPeak_read
end KiwiLean.R412.BitWork
