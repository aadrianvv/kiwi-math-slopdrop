#!/usr/bin/env python3
"""Exploratory quantified LIA screen: not a proof if any output is unknown."""
import itertools,sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from verify_finite_clumsy_l import solver,conj,disj,le,lt,neg
def eq(x,y):return f'(= {x} {y})'
def ab(x,y):return f'(ite {le(x,y)} (- {y} {x}) (- {x} {y}))'
def mx(x,y):return f'(ite {le(x,y)} {y} {x})'
def mn(x,y):return f'(ite {le(x,y)} {x} {y})'
def dist(x,y,a,b):return mx(ab(x,a),ab(y,b))
def point(x,y):return conj((le('0',x),le(x,'M'),le('0',y),le(y,'N')))
def lex(x,y,a,b):return disj((lt(x,a),conj((eq(x,a),lt(y,b)))))
def bound(a,b):return conj((le('0',a),le(a,'M'),le('0',b),le(b,'N')))
def amin(xx):return mn(xx[0],mn(xx[1],xx[2]))
def amax(xx):return mx(xx[0],mx(xx[1],xx[2]))
PP=[(f'a{i}',f'b{i}') for i in range(3)]
conditions=[le('3','N'),le('N','M'),le('M','(- (* 6 N) 4)')]
for a,b in PP:conditions.append(point(a,b))
for (a,b),(c,d) in zip(PP,PP[1:]):conditions.append(lex(a,b,c,d))
# Ordinary distinguishability of all adjacent pairs on each boundary forces these.
u=[f'(+ {a} {b})' for a,b in PP];v=[f'(- {a} {b})' for a,b in PP]
p,q,r,s=amin(u),amax(u),amin(v),amax(v)
conditions += [le(f'(+ {p} {r})','0'),le(f'(- {p} {s})','0'),
               le('(* 2 M)',f'(+ {q} {s})'),le('(* 2 N)',f'(- {q} {r})')]
coll=[]
for i,(a,b) in enumerate(PP):
 coll.extend([(f'v{i}',dist('x','y',a,b)),(f'w{i}',dist('X','Y',a,b))])
bind=' '.join(f'({a} {b})' for a,b in coll)
perms=disj(conj(eq(f'v{i}',f'w{j}') for i,j in enumerate(P))
           for P in itertools.permutations(range(3)))
cond=conj((point('x','y'),point('X','Y'),lex('x','y','X','Y'),f'(let ({bind}) {perms})'))
conditions.append(f'(not (exists ((x Int)(y Int)(X Int)(Y Int)) {cond}))')
extra=sys.argv[1] if len(sys.argv)>1 else 'true'
conditions.append(extra)
code='(set-logic LIA)\n'+''.join(f'(declare-const {x} Int)\n' for x in ['M','N']+[x for p in PP for x in p])
code+=''.join(f'(assert {c})\n' for c in conditions)
z=solver(code,180000)
print(z,flush=True)
if z[0]!=-1:raise SystemExit(1)
