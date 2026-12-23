import KiwiLean.S0047.BandReembedding
/-! Transfer both signs under arbitrary genuine sized strip chains and a
band that contains the required *ordinary* small targets. In particular any
two-row staircase cut with at most four strip colors is sufficient. -/
namespace KiwiLean.S0047.Cut
noncomputable section
open OAI.Saxl

theorem signed_band_cut (h s : ℕ) {μ ν : YoungDiagram} (t : Tableau (staircase (h+s)).card μ)
    (r : Tableau (staircase h).card ν) {bs : List ℕ} (H : SizedStripChain bs ν μ)
    (hd : ∀ p : Bool, HasSignedCyclic r p)
    (hband : ∀ (η : YoungDiagram) (v : Tableau (bandSize h s) η), η.colLen 0≤bs.length →
      ∃ L : Representation.IntertwiningMap (spechtRep v) (cyclic (wordRep _ _) (stairBandWord h s)).toRepresentation, L≠0) :
    ∀ p : Bool, HasSignedCyclic t p := by
  classical
  let e := cutPositions h s; let u := stairBandWord h s
  let A := fun z : Fin ((staircase (h+s)).colLen 0 * (staircase (h+s)).colLen 0) =>
    s ≤ ((finProdFinEquiv.symm z).1).val
  obtain ⟨c,F,hF,hFe⟩ := placed_strip_restriction H r t e
  have hF0 : F≠0 := by
    intro he
    let x : Specht r := ⟨polytabloid r,mem_cyclic _ _⟩
    obtain ⟨y,hy⟩ := hF x
    exact polytabloid_ne_zero r (congrArg Subtype.val (hy.symm.trans (LinearMap.congr_fun he y)))
  have hb (g : Equiv.Perm (Fin (bandSize h s))) (hg : c ∘ g=c) (x : Specht t) :
      F (spechtRep t (sumPerm e 1 g) x)=F x := by rw [hFe 1 g hg,map_one]; rfl
  have ha (g : Equiv.Perm (Fin (staircase h).card)) (x : Specht t) :
      F (spechtRep t (sumPerm e g 1) x)=spechtRep r g (F x) := hFe g 1 rfl x
  let Q := bandOrbitMap e (spechtRep t) c F
  have hQ : Q≠0 := bandOrbitMap_nonzero e (spechtRep t) c F hF0 hb
  obtain ⟨q,L,x,z,hLm,hDet⟩ := band_vector_detection r Q hQ u hband
  intro p
  let k := if q then p else !p
  have kp : (k==q)=p := by dsimp [k]; cases q <;> cases p <;> rfl
  obtain ⟨v,hv,hvF,f,hf⟩ := shifted_signed_seed h s r k (hd k)
  let G := (subrepInclusion (cyclic (wordRep _ _) v)).comp f
  let := specht_irreducible r
  have fi : Function.Injective f := (Representation.IsIrreducible.injective_or_eq_zero (W:=(cyclic (wordRep _ _) v).toSubmodule) f).resolve_right hf
  have hG : Function.Injective G := Subtype.val_injective.comp fi
  let T := colourPost G.toLinearMap Q
  have hT (i j y w) : T (spechtRep t (sumPerm e i j) y) w = wordRep _ _ i (T y (w ∘ j)) := by
    change G (bandOrbitMap e (spechtRep t) c F _ _)=_
    rw [bandOrbitMap_equivariant e (spechtRep t) (spechtRep r) c F ha]
    exact LinearMap.congr_fun (G.isIntertwining' i) _
  have hTm (y : Specht t) (w : Fin (bandSize h s) → Fin bs.length) : T y w ∈ cyclic (wordRep _ _) v := (f (Q y w)).property
  let U := sectorProj _ _ q u
  let V := cyclic (wordRep _ _) (positionProduct e v U)
  let M := bandGlue e T L.toLinearMap
  have hM : M≠0 := bandGlue_injective_post e G.toLinearMap hG Q L.toLinearMap x z hDet
  have he (g) (hg : g∈sectorGroup (fun i => (e i).isLeft = true)) (y) : M (spechtRep t g y)=wordRep _ _ g (M y) := by
    let g' : sectorGroup (fun i => (e i).isLeft = true) := ⟨g,hg⟩
    have eq : sumPerm e (leftRestriction e g') (rightRestriction e g')=g := sumPerm_restrictions e g'
    rw [←eq]; exact bandGlue_equivariant e (spechtRep t) T hT L _ _ y
  have hr (y : Specht t) : M y∈V := bandGlue_mem e v U T hTm L.toLinearMap hLm y
  have sec (y : Specht t) (w) (hw : M y w≠0) : wordSector (fun i => (e i).isLeft = true) A w := by
    by_contra he
    exact hw (bandGlue_sector e A v U (cyclic_alphabet A _ (shiftedStairWord_alphabet h s) v hv)
      (sector_band_alphabet h s q) T hTm L.toLinearMap hLm y w he)
  obtain ⟨P,hP⟩ := sector_support_transfer (spechtRep t) _ A (positionProduct e v U) M hM he hr sec
  rw [←kp]
  exact subrange_support (wordRep _ _) (wordRep _ _) (spechtRep t) (signedCyclic (h+s) (k==q))
    (signedCutMap (h+s) s (k==q)) V (product_signed_cut_range h s k q v hv hvF) P hP

theorem double_two_band_cut (h : ℕ) (hh : 1≤h) {μ ν : YoungDiagram} (t : Tableau (staircase (h+2)).card μ)
    (r : Tableau (staircase h).card ν) {bs : List ℕ} (H : SizedStripChain bs ν μ) (hc : bs.length≤4)
    (hd : ∀ p : Bool, HasSignedCyclic r p) : ∀ p : Bool, HasSignedCyclic t p :=
  signed_band_cut h 2 t r H hd (fun η v hη => twoBand_support h hh η v (by omega))

#print axioms signed_band_cut
#print axioms double_two_band_cut
end
end KiwiLean.S0047.Cut
