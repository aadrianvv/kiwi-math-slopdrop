import KiwiLean.S0047.RimRows
/-! Small pure kernel for the signed staircase base certificate; no representation or external witness is axiomatized here. -/
namespace KiwiLean.S0047.BaseCert
def mass (n:ℕ) (f:ℕ→ℕ):ℕ:=((List.range n).map f).sum

def lowerCut (l:ℕ→ℕ) (i k y:ℕ):ℕ:=if y ≤ i then max (l y) k else l y

def upperCut (u:ℕ→ℕ) (i k y:ℕ):ℕ:=if i≤y then min (u y) k else u y

def fitsLower (n q:ℕ)(l u x:ℕ→ℕ):Bool:=
  (List.range n).all fun i=>decide (x i≤l i) || decide (mass n (upperCut u i (x i-1))<q)

def fitsUpper (n q:ℕ)(l u y:ℕ→ℕ):Bool:=
  (List.range n).all fun i=>decide (u i≤y i) || decide (q<mass n (lowerCut l i (y i+1)))

def needLow (n q:ℕ)(l u:ℕ→ℕ)(i k:ℕ):Bool:=
  decide (k≤l i) || decide (mass n (upperCut u i (k-1))<q)

def needHigh (n q:ℕ)(l u:ℕ→ℕ)(i k:ℕ):Bool:=
  decide (u i≤k) || decide (q<mass n (lowerCut l i (k+1)))

def stripFits (n d:ℕ) (l u:ℕ→ℕ) (v:List ℕ):Bool:=
  (List.range n).all fun i=>needLow n n l u i (readRow v i) &&
    (decide (n≤ i+d) || needHigh n n l u (i+d) (readRow v i))

def validCode (q:ℕ) (v:List ℕ):Bool:=decide (v.SortedGE ∧ (∀i∈v,0< i) ∧ v.sum=q)

def tri (m:ℕ):ℕ:=m*(m+1)/2

def minusHook (f:ℕ→ℕ)(j i:ℕ):ℕ:=
  f i-(if i=0 then j else if i<j.choose 2+1 then 1 else 0)

def needRank (m j t:ℕ):ℕ:=let k:=if t<j-1 then t else t+1;k*m-k.choose 2

def kernelFits (m j:ℕ)(lo hi:ℕ→ℕ):Bool:=
  decide (2≤j ∧ 2*j≤m ∧ 0<tri m ∧ j.choose 2<tri m ∧ j≤lo 0 ∧ 0<lo (j.choose 2)) &&
  (List.range (m-j)).all fun t=>decide (t=0) ||
    decide (needRank m j t≤mass (tri m) (fun i=>min (minusHook lo j i) t)) ||
    decide (needRank m j t+mass (tri m) (fun i=>minusHook hi j i-t)≤tri m-j-j.choose 2)

def domFits (m : ℕ) (v : List ℕ) : Bool :=
  (List.range (tri m + 1)).all fun k =>
    decide (mass k (fun i=>m-i) ≤ mass k (readRow v))

def stairColumnFlip (m : ℕ) : Bool := decide (Even ((tri m-(m+1)/2)/2))

inductive Cover where
  | fork (i k : ℕ) (left right : Cover)
  | kernel (j : ℕ) (lower upper : List ℕ)
  | critical
  | one (rows : List ℕ)
  | four (rows : List ℕ)

def startLo (i : ℕ) : ℕ := if i=0 then 2 else if i≤2 then 1 else 0

def checkTree (m : ℕ) (d1 d4 : List ℕ → Bool) (l u : ℕ → ℕ) : Cover → Bool
  | .fork i k left right =>
    checkTree m d1 d4 l (upperCut u i k) left &&
      checkTree m d1 d4 (lowerCut l i (k+1)) u right
  | .kernel j x y =>
    fitsLower (tri m) (tri m) l u (readRow x) &&
    fitsUpper (tri m) (tri m) l u (readRow y) &&
    kernelFits m j (readRow x) (readRow y)
  | .critical =>
    decide (1 < tri m) && needLow (tri m) (tri m) l u 0 m &&
    needHigh (tri m) (tri m) l u 0 m && needHigh (tri m) (tri m) l u 1 1
  | .one v => d1 v && stripFits (tri m) 1 l u v
  | .four v => d4 v && stripFits (tri m) 4 l u v
end KiwiLean.S0047.BaseCert
