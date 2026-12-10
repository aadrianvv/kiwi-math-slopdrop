#!/usr/bin/env python3
"""Explore theta-core local multiset resolving sets over unbounded lengths."""
import argparse,itertools
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import verify_finite_clumsy_l as li

Z='0'; O='1'
A,B,C='a','b','c'
L=[A,B,C]
def add(x,y):return li.plus(x,y)
def sub(x,y):return li.minus(x,y)
def eq(x,y):return f'(= {x} {y})'
def conj(*cs):return li.conj(cs)
def disj(*cs):return li.disj(cs)
def allcases(cs):return li.disj(cs)
def le(x,y):return li.le(x,y)
def neg(x):return li.neg(x)
def ite(k,x,y):return f'(ite {k} {x} {y})'
def mn(x,y):return ite(le(x,y),x,y)
def ab(x,y):return ite(le(x,y),sub(y,x),sub(x,y))
def samepar(x,y):return eq(f'(mod (- {x} {y}) 2)',Z)
def dom(i,x):return conj(le(Z,x),le(x,L[i]))
def glob():return conj(le(O,A),le('2',B),le(A,B),le(B,C))
def dist(i,x,j,y):
    # A is the shortest terminal-to-terminal path length.
    x1=sub(L[i],x); y1=sub(L[j],y)
    d=mn(mn(add(x,y),add(x1,y1)),mn(add(add(x,A),y1),add(add(x1,A),y)))
    return mn(d,ab(x,y)) if i==j else d

def collided(j,z,S, prefix):
    bindings=[]
    for i,(r,s) in enumerate(S):
        bindings.extend([(f'{prefix}u{i}',dist(j,z,r,s)),(f'{prefix}v{i}',dist(j,add(z,O),r,s))])
    equal=allcases(conj(*(eq(f'{prefix}u{i}',f'{prefix}v{k}') for i,k in enumerate(perm)))
                 for perm in itertools.permutations(range(len(S))))
    b=' '.join(f'({l} {r})' for l,r in bindings)
    return f'(let ({b}) {equal})'

def edge(j,z):return conj(le(Z,z),li.lt(z,L[j]))

def query(cs,variables=(),qf=True):
    return f'(set-logic {"QF_LIA" if qf else "LIA"})\n'+''.join(f'(declare-const {x} Int)\n' for x in [A,B,C]+list(variables))+''.join(f'(assert {c})\n' for c in [glob()]+list(cs))

def show(name,cs,variables,ms,qf=True):
    code,detail=li.solver(query(cs,variables,qf),ms)
    print(name,code,detail,flush=True)
    if code!=-1: raise RuntimeError(f"{name} did not verify: {code}")
    return code

def cases():
    SB= samepar(A,B);SC=samepar(A,C)
    both=conj(neg(SB),neg(SC))
    thin=conj(eq(B,C),eq(B,add(A,O)))
    oneB=conj(SB,neg(SC));oneC=conj(neg(SB),SC)
    exceptI=conj(oneB,eq(A,B))
    expI=conj(eq(A,'2'),eq(C,'3'))
    expII=eq(A,'2')
    def half_even(l):return f'(* 2 (+ 1 (div (- {l} a) 4)))'
    return [
     ('two_mid',conj(oneC,li.lt(A,C)),[(0,Z),(2,half_even(C))]),
     ('two_mid2',conj(oneB,li.lt(A,B)),[(0,Z),(1,half_even(B))]),
     ('two_both',conj(both,neg(thin)),[(1,O),(2,O)]),
     ('three_I',conj(exceptI,li.lt('2',A)),[(0,Z),(0,A),(0,O)]),
     ('three_I_a2',conj(exceptI,eq(A,'2'),neg(expI)),[(0,Z),(0,A),(2,O)]),
     ('three_I_exception',conj(exceptI,expI),[(0,Z),(0,O),(1,O)]),
     ('three_II',conj(both,thin,li.lt('2',A)),[(0,Z),(0,A),(0,O)]),
     ('three_II_a1',conj(both,thin,eq(A,O)),[(0,Z),(1,O),(2,O)]),
     ('three_II_exception',conj(both,thin,expII),[(0,Z),(1,O),(2,O)]),
    ]

def upper(ms):
    for name,p,S in cases():
        for j in range(3):
            show(f'{name}-edge{j}',[p,edge(j,'z'),collided(j,'z',S,'cv')],['z'],ms)

def lower(ms,typ):
    if typ=='I':
        pars=conj(eq(A,B),neg(samepar(A,C)))
    else:
        pars=conj(eq(B,C),eq(B,add(A,O)))
    for i,j in itertools.combinations_with_replacement(range(3),2):
        bad=[]
        for k in range(3):
            bad.append(f'(exists ((z Int)) {conj(edge(k,"z"),collided(k,"z",[(i,"x"),(j,"y")],"cv"))})')
        diff=neg(eq(dist(i,'x',j,'y'),Z))
        show(f'lower-{typ}-{i}{j}',[pars,dom(i,'x'),dom(j,'y'),diff,neg(allcases(bad))],['x','y'],ms,False)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('mode',choices=['upper','I','II'])
    p.add_argument('--ms',type=int,default=20000)
    args=p.parse_args()
    if args.mode=='upper':upper(args.ms)
    else:lower(args.ms,args.mode)
