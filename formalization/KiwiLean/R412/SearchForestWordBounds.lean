import KiwiLean.R412.SearchForestPolynomial

/-! Common binary width for prices, addresses, computed distances, candidate radii,
binary ceiling powers, demand counts and cut arithmetic in the actual forest. -/
set_option autoImplicit false
open Finset SimpleGraph
namespace KiwiLean.R412.Routing.Diagram.Search.ForestMeter
open Stretch.Cone Stretch.Cone.Run Stretch
variable {X J:Type} [DecidableEq X] [Fintype X]

def priceWidth (n:ℕ) := 2*n*n^2
def shapeSize (n:ℕ) :=
  forestCost n (4*n^2+1)+depth n+(depth n+1)*(radiusMax n+1)+2*n^2+2*n+12
def storageWidth (n:ℕ) := (shapeSize n+2)^4+priceWidth n+n^2+2*n+9
theorem storage_width_growth : VisitGrowth (id:ℕ→ℕ) storageWidth := by
  have hn:=VisitGrowth.self (id:ℕ→ℕ)
  have hc:=((VisitGrowth.const 4).mul (hn.pow 2)).add (VisitGrowth.const 1)
  have hf:=total_growth hn hc
  have hk:=depth_growth hn
  have hr:VisitGrowth id radiusMax := hn.mul (((VisitGrowth.const 4).mul hn).pow 6)
  have pair:=((hk.add (VisitGrowth.const 1)).mul (hr.add (VisitGrowth.const 1)))
  have count:=((VisitGrowth.const 2).mul (hn.pow 2))
  have dbl:=((VisitGrowth.const 2).mul hn)
  have hh:VisitGrowth id shapeSize := (((((hf.add hk).add pair).add count).add dbl).add (VisitGrowth.const 12))
  have hw:VisitGrowth id priceWidth := dbl.mul (hn.pow 2)
  exact ((((((hh.add (VisitGrowth.const 2)).pow 4).add hw).add (hn.pow 2)).add dbl).add (VisitGrowth.const 9))
theorem true_price_cap (n:ℕ) : (2*n)^(n^2)≤2^priceWidth n := by
  unfold priceWidth; rw [pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
def gathered (ps:List (J×ℕ)) := (ps.map Prod.snd).sum
theorem gathered_bound (ps:List (J×ℕ)) (P:ℕ) (h:∀p∈ps,p.2≤P) : gathered ps≤ps.length*P := by
  induction ps with
  | nil => simp [gathered]
  | cons p ps ih =>
    have hh:=h p (by simp); have ht:=ih (fun u hu=>h u (List.mem_cons_of_mem _ hu))
    change p.2+gathered ps≤_
    rw [List.length_cons,Nat.succ_mul]; omega
theorem exact_bank_width (e:EdgeQ X) (c:ℕ) (xs:List X) (hv:∀u,u∈xs) (hx:xs.Nodup) (o:X) {G:SimpleGraph X}
    (H:Represents (edgeVal e) G) (hg:G.Connected) (hn:2≤Fintype.card X) (t:ℕ) (ht:t≤Fintype.card X^2) :
    let js:=(arcMeter e xs).1
    let a:=runRounds e c xs (names H).src (names H).dst o js t
    a.prices.length≤Fintype.card X^2 ∧ ∀p∈a.prices,0<p.2 ∧ p.2≤2^priceWidth (Fintype.card X) := by
  let js:=(arcMeter e xs).1; let E:=names H; let hp:=arcs_order e xs hv hx
  let L:=rounds (edgeVal e) xs E.src E.dst o t
  have hg1:=runRounds_val e c xs hv E.src E.dst o js hp t; have hg2:=rounds_spec (edgeVal e) xs o E t
  have hrows: (runRounds e c xs E.src E.dst o js t).prices=bank js (demand (edgeVal e) xs o E t) := by
    rw [hg1.2,hg2.1,read_store]
  dsimp only; rw [hrows]
  refine ⟨(length_bank js hp _).le.trans (arc_card _),?_⟩
  intro p hmem; obtain ⟨j,_,rfl⟩:=List.mem_map.mp hmem
  have hL : (j,demand (edgeVal e) xs o E t j)∈L.entries := by
    change _∈(rounds (edgeVal e) xs E.src E.dst o t).entries
    rw [hg2.1]; exact mem_image.mpr ⟨j,mem_univ _,rfl⟩
  have h:=(price_bits o H hv hg hn t ht).2 _ hL
  exact ⟨h.1,h.2.trans (true_price_cap _)⟩
theorem bank_word_ops (n:ℕ) (ps:List (J×ℕ)) (hm:ps.length≤n^2) (hp:∀p∈ps,p.2≤2^priceWidth n) :
    gathered ps≤2^storageWidth n ∧ ∀p∈ps,
      ps.length*p.2≤2^storageWidth n ∧ ps.length*p.2/(gathered ps)+1≤2^storageWidth n := by
  have hm':n^2*2^priceWidth n≤2^(n^2+priceWidth n) := by
    rw [pow_add]; exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
  let q:=n^2+priceWidth n
  have hq:q+1≤storageWidth n := by unfold storageWidth q; omega
  have hb:2^q+1≤2^storageWidth n := by
    have hpos:0<2^q:=pow_pos (by decide) _
    have ht:=Nat.pow_le_pow_right (by decide : 1≤2) hq
    rw [pow_succ] at ht; omega
  have hlen:=Nat.mul_le_mul_right (2^priceWidth n) hm
  have tot:=(gathered_bound ps _ hp).trans (hlen.trans hm')
  refine ⟨tot.trans (by change 2^q≤_; omega),?_⟩
  intro p hmemb
  have h:(ps.length*p.2)≤2^q := (Nat.mul_le_mul hm (hp p hmemb)).trans hm'
  have hd:=Nat.div_le_self (ps.length*p.2) (gathered ps)
  exact ⟨h.trans (by omega),by omega⟩
inductive RadiusVisit (n k:ℕ) : ℕ→ℕ→Prop
  | root : RadiusVisit n k k n
  | center {h R i} : RadiusVisit n k (h+1) R→2*i≤R→RadiusVisit n k h (R/2+2*i)
  | side {h R i z} : RadiusVisit n k (h+1) R→2*i≤R→RadiusVisit n k h (R+2*i-z)
theorem visit_budget {n k h R:ℕ} (a:RadiusVisit n k h R) : R*2^h≤n*2^k := by
  induction a with
  | root => exact le_rfl
  | @center h R i _ hi ih =>
    calc
      _ ≤ (2*R)*2^h := Nat.mul_le_mul_right _ (by omega)
      _ = R*2^(h+1) := by rw [pow_succ]; ring
      _ ≤ _ := ih
  | @side h R i z _ hi ih =>
    calc
      _ ≤ (2*R)*2^h := Nat.mul_le_mul_right _ (by omega)
      _ = R*2^(h+1) := by rw [pow_succ]; ring
      _ ≤ _ := ih
omit [Fintype X] in
theorem center_visit {n k h R:ℕ} (v:RadiusVisit n k (h+1) R) (src dst:J→X) (xs:List X)
    (js:List J) (S:Finset X) (r:RankQ X) :
    RadiusVisit n k h (centerStep src dst xs js k R S r).1.t :=
  RadiusVisit.center v (sparseScan_twice src dst js S k R _)
theorem side_visit {n k h R:ℕ} (v:RadiusVisit n k (h+1) R) (src dst:J→X) (e:EdgeQ X) (c:ℕ)
    (xs:List X) (js:List J) (t:ℕ) (U A:Finset X) (o:X) (r:RankQ X) :
    let p:=wedgeStep src dst e c xs js k (R/block k) t U A o r
    RadiusVisit n k h (R+2*p.1.i-p.1.rz) :=
  RadiusVisit.side v (sparseScan_twice src dst js U k R _)
theorem visit_radius {n h R:ℕ} (hn:2≤n) (v:RadiusVisit n (depth n) h R) : R≤radiusMax n :=
  (Nat.le_mul_of_pos_right _ (pow_pos (by decide : 0<2) _)).trans
    ((visit_budget v).trans (Nat.mul_le_mul_left n (depth_power n hn)))
omit [Fintype X] in
theorem cut_counts (src dst:J→X) (U A:Finset X) (js:List J) :
    (edgeScan src dst U A js).1.1≤js.length ∧ (edgeScan src dst U A js).1.2≤2*js.length := by
  induction js with
  | nil => exact ⟨le_rfl,le_rfl⟩
  | cons j js ih =>
    have hb:boundaryBit src dst U A j≤1 := by unfold boundaryBit; split <;> decide
    have hv:volumeBit src dst A j≤2 := by unfold volumeBit; split <;> split <;> decide
    change boundaryBit src dst U A j+(edgeScan src dst U A js).1.1≤js.length+1 ∧
      volumeBit src dst A j+(edgeScan src dst U A js).1.2≤2*(js.length+1)
    omega
theorem pow2Q_binary (n j:ℕ) (hj:j≤2*n) : (pow2Q j).1≤2^storageWidth n := by
  rw [pow2Q_value]
  apply Nat.pow_le_pow_right (by decide)
  unfold storageWidth; omega
theorem shape_scope (n:ℕ) :
    n≤shapeSize n ∧ depth n≤shapeSize n ∧ radiusMax n≤shapeSize n ∧ depth n*radiusMax n≤shapeSize n ∧
    2*n^2≤shapeSize n ∧ forestCost n (4*n^2+1)≤shapeSize n := by
  have h:radiusMax n≤(depth n+1)*(radiusMax n+1) := by
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hk:depth n*radiusMax n≤(depth n+1)*(radiusMax n+1) :=
    Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
  unfold shapeSize; omega
theorem shape_cover (n x:ℕ) (hx:x≤(shapeSize n+2)^4) : x≤2^storageWidth n := by
  have hw:(shapeSize n+2)^4≤storageWidth n := by unfold storageWidth; omega
  exact (hx.trans hw).trans Nat.lt_two_pow_self.le
theorem local_word_arithmetic (n a b c:ℕ) (ha:a≤shapeSize n) (hb:b≤shapeSize n) (hc:c≤shapeSize n) :
    a+b≤2^storageWidth n ∧ a+2*b≤2^storageWidth n ∧ a*b≤2^storageWidth n ∧ a*b+c≤2^storageWidth n := by
  let s:=shapeSize n
  have hw:s^2+s+2*s+1≤(s+2)^4 := by nlinarith [Nat.zero_le (s^4),Nat.zero_le (s^3),Nat.zero_le (s^2)]
  have hm:a*b≤s^2:=by rw [pow_two]; exact Nat.mul_le_mul ha hb
  change a≤s at ha; change b≤s at hb; change c≤s at hc
  exact ⟨shape_cover _ _ (by change _≤(s+2)^4; omega),shape_cover _ _ (by change _≤(s+2)^4; omega),
    shape_cover _ _ (by change _≤(s+2)^4; omega),shape_cover _ _ (by change _≤(s+2)^4; omega)⟩
theorem native_probe_words {n h R:ℕ} (hn:2≤n) (v:RadiusVisit n (depth n) h R)
    (src dst:J→Fin n) (js:List J) (hm:js.length≤2*n^2) (U A:Finset (Fin n)) (i:ℕ)
    (hi:i≤depth n*(R/block (depth n))) (g:Adj (Fin n)) (x y:Fin n) :
    let a:=edgeScan src dst U A js
    x.val≤2^storageWidth n ∧ y.val≤2^storageWidth n ∧ (R/block (depth n))*a.1.1≤2^storageWidth n ∧
      a.1.2≤2^storageWidth n ∧ R/2+2*i≤2^storageWidth n ∧ rank g x y+2*i≤2^storageWidth n := by
  let s:=shapeSize n
  obtain ⟨hN,hk,hR,hI,hm0,_⟩:=shape_scope n
  have hR':R≤radiusMax n:=visit_radius hn v
  have hd:(R/block (depth n))≤s:=(Nat.div_le_self ..).trans (hR'.trans hR)
  have ht:i≤s:=hi.trans ((Nat.mul_le_mul_left _ ((Nat.div_le_self ..).trans hR')).trans hI)
  have hc:=cut_counts src dst U A js
  have hb:=(hc.1.trans hm).trans hm0; have hV:=hc.2.trans (Nat.mul_le_mul_left 2 (hm.trans hm0))
  have hdist:rank g x y≤s:=(by simpa only [Fintype.card_fin] using rank_cap g x y : rank g x y≤n).trans hN
  have hzero:0≤s:=Nat.zero_le _
  have md:=local_word_arithmetic n (R/block (depth n)) (edgeScan src dst U A js).1.1 0 hd hb hzero
  have mr:=local_word_arithmetic n (R/2) i 0 ((Nat.div_le_self ..).trans (hR'.trans hR)) ht hzero
  have mq:=local_word_arithmetic n (rank g x y) i 0 hdist ht hzero
  have twice:2*s≤2^storageWidth n := by simpa using (local_word_arithmetic n 0 s 0 hzero le_rfl hzero).2.1
  have addr (z:Fin n) : z.val≤2^storageWidth n := z.isLt.le.trans (hN.trans (by omega))
  exact ⟨addr x,addr y,md.2.2.1,hV.trans twice,mr.2.1,mq.2.1⟩

/-- The arithmetic bound independently of vertex names. The weak bound
on i includes the real zero fallback when the radius range is empty. -/
theorem arbitrary_probe_words {h R:ℕ} (hn:2≤Fintype.card X)
    (v:RadiusVisit (Fintype.card X) (depth (Fintype.card X)) h R)
    (src dst:J→X) (js:List J) (hm:js.length≤2*(Fintype.card X)^2) (U A:Finset X)
    (i:ℕ) (g g':Adj X) (o x y:X) (hi:i≤depth (Fintype.card X)*(R/block (depth (Fintype.card X)))) :
    let n:=Fintype.card X; let M:=2^storageWidth n; let e:=edgeScan src dst U A js
    (R/block (depth n))*e.1.1≤M ∧ e.1.2≤M ∧ rank g o x+rank g' o y≤M ∧ rank g o x+2*i≤M ∧ R+2*i≤M := by
  let n:=Fintype.card X; let s:=shapeSize n
  obtain ⟨hN,_,hR,hI,hm0,_⟩:=shape_scope n
  have cap:R≤radiusMax n:=visit_radius hn v
  have d:R/block (depth n)≤s := (Nat.div_le_self ..).trans (cap.trans hR)
  have ih:i≤s := hi.trans ((Nat.mul_le_mul_left _ ((Nat.div_le_self ..).trans cap)).trans hI)
  have e:=cut_counts src dst U A js
  have B:=(e.1.trans hm).trans hm0; have V:=e.2.trans (Nat.mul_le_mul_left 2 (hm.trans hm0))
  have rx:rank g o x≤s:=(rank_cap g o x).trans hN; have ry:rank g' o y≤s:=(rank_cap g' o y).trans hN
  have zero:0≤s:=Nat.zero_le _
  have a:=local_word_arithmetic n (R/block (depth n)) (edgeScan src dst U A js).1.1 0 d B zero
  have twice:2*s≤2^storageWidth n:=by simpa using (local_word_arithmetic n 0 s 0 zero le_rfl zero).2.1
  exact ⟨a.2.2.1,V.trans twice,(local_word_arithmetic n _ _ 0 rx ry zero).1,
    (local_word_arithmetic n _ _ 0 rx ih zero).2.1,(local_word_arithmetic n R i 0 (cap.trans hR) ih zero).2.1⟩
#print axioms arbitrary_probe_words
#print axioms storage_width_growth
#print axioms exact_bank_width
#print axioms bank_word_ops
#print axioms center_visit
#print axioms side_visit
#print axioms native_probe_words
end KiwiLean.R412.Routing.Diagram.Search.ForestMeter
