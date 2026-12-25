import KiwiLean.S0047.EnlargedTileTemplate
import KiwiLean.S0047.EnlargedAdaptivePhysical
/-! A checked column certificate for both true split-square sectors.
The two reserved columns may occupy arbitrary positions, including
when the target has additional nonempty columns. -/
namespace KiwiLean.S0047.Marked
noncomputable section
open OAI.Saxl OAI.Saxl.Columns OAI.UniversalTensorSquare ColumnLR Representation Shape
def tilesAway (K:ℕ) : List (ℕ×ℕ) → ℕ → Bool
  | [],_=>true
  | (a,b)::ps,o=>decide (b=0 ∨ 4≤o ∧ o+a+4≤K) && tilesAway K ps (o+a)
private lemma away_sound (K:ℕ) (ps:List (ℕ×ℕ)) (o:ℕ) (ok:tilesAway K ps o=true):
    OAI.Saxl.FlagColumns.columnsAway K ps o:=by
  induction ps generalizing o with
  | nil=>trivial
  | cons p ps ih=>
    rcases p with ⟨a,b⟩
    obtain ⟨H,T⟩:=Bool.and_eq_true_iff.mp ok
    exact ⟨fun ne=>(of_decide_eq_true H).resolve_left ne,ih _ T⟩

def goodTiles (K r d:ℕ) (ps:List (ℕ×ℕ)) : Prop :=
  (ps.map Prod.fst).sum=K ∧ (ps.map Prod.snd).sum=2*r ∧ (ps.map (fun p=>p.1+p.2)).sum=K+2*r ∧
  (∀ p∈ps, 1≤p.1 ∧ p.1≤d ∧ (p.2≠0→p.1=d) ∧ Even p.2) ∧
  (ps.map Prod.snd).countP (fun a=>decide (0<a))≤8 ∧ tilesAway K ps 0=true
instance (K r d:ℕ) (ps:List (ℕ×ℕ)):Decidable (goodTiles K r d ps):=by unfold goodTiles;infer_instance

theorem signed_of_tile_template (n:ℕ) (hn:65≤n) {m r d:ℕ} (hm:parityIndex n=m)
    (rad:armRadius n=r) (du:d≤4) (μ:YoungDiagram) (V:Tableau n μ)
    (ps:List (ℕ×ℕ)) (x y:ℕ) (l lo:List ℕ) (tiles:goodTiles (2*m-1) r d ps)
    (order:((x+3)::(y+2)::l).Perm lo) (fit:prefixFits μ lo)
    (sub:subColumnsCheck (ps.map (fun p=>p.1+p.2)) (x::y::l)=true):
    ∀p,0<signedMultiplicity (largeTableau n hn) V p:=by
  have M:10≤m:=hm ▸ parityIndex_ge_ten hn
  have de:r%2≤1:=by omega
  have er:r=2*(r/2)+r%2:=by omega
  have E:candidate m (r/2) (r%2)=largeDiagram n hn:=by
    rw [candidate_eq_enlarged _ _ _ (by omega:4≤m)]
    unfold largeDiagram;congr 1 <;>omega
  let T:Tableau n (candidate m (r/2) (r%2)):=E.symm ▸ largeTableau n hn
  obtain ⟨B,Q,BQ,bounded,slots,away⟩:=tiles
  obtain ⟨X,Y,other,orig,incl⟩:=prefix_lift_reserved μ order fit
  let s:=columnShape (ps.map (fun p=>p.1+p.2));let e:=columnShape (ps.map Prod.snd)
  have size:s.card=candidateBandSize T:=by
    rw [candidateBandSize_eq (by omega:4≤m) de er T,show s.card=(ps.map (fun p=>p.1+p.2)).sum from columnShape_card _];exact BQ
  have support:∀u:Tableau (candidateBandSize T) s,∃f:IntertwiningMap (spechtRep u)
      (cyclic (wordRep _ _) (candidateBandWord (by omega:4≤m) T)).toRepresentation,f≠0:=by
    intro u
    let a:=canonicalTableau (ShortColumns.shape (r/2) (r%2)) ((ShortColumns.card _ _ de).trans er.symm)
    obtain ⟨F,Fr,Fc⟩:=columnShape_placement (ps.map (fun p=>p.1+p.2))
    obtain ⟨G,Gr,Gc⟩:=columnShape_placement (ps.map Prod.snd)
    apply candidateBandWord_support_of_columns (by omega:4≤m) de er du T a a ps B Q
      (fun p h=>⟨(bounded p h).1,(bounded p h).2.1⟩) (fun p h=>(bounded p h).2.2.1)
      (away_sound _ _ _ away) s e ((columnShape_card _).trans Q) ?_ ?_ F Fr Fc G Gr Gc u
    · apply even_colshape;intro z hz; obtain ⟨p,h,rfl⟩:=List.mem_map.mp hz
      exact (bounded p h).2.2.2
    · simpa only [e,columnShape_rowLen] using slots
  have out:=signed_of_reserved_subband M T X Y other μ orig V s size ((sub_columns_sound sub).trans incl) support
  intro p
  rw [←signedMultiplicity_shape E rfl T (largeTableau n hn) V V p];exact out p
#print axioms signed_of_tile_template
end
end KiwiLean.S0047.Marked
