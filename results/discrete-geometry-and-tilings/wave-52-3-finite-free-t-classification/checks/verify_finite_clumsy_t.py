#!/usr/bin/env python3
"""Parametric coverage verification using lower-left or upper-right critical
anchors. All tests treat a,b symbolically; timeout or unknown is not a proof.
"""
import argparse,ctypes as C,itertools,time
from pathlib import Path
ZERO='0'
ONE='1'
DUAL=False
ARTIFACTS=None
def plus(*xx):
    xx=[x for x in xx if x!=ZERO]
    return ZERO if not xx else xx[0] if len(xx)==1 else '(+ '+' '.join(xx)+')'
def minus(x,y):return x if y==ZERO else f'(- {x} {y})'
def le(x,y):return f'(<= {x} {y})'
def lt(x,y):return f'(< {x} {y})'
def neg(x):return f'(not {x})'
def conj(xx):
    xx=list(xx)
    return 'true' if not xx else xx[0] if len(xx)==1 else '(and '+' '.join(xx)+')'
def disj(xx):
    xx=list(xx)
    return 'false' if not xx else xx[0] if len(xx)==1 else '(or '+' '.join(xx)+')'
A,B='a','b'
AA=plus(A,A)
ARMS=[[(ZERO,AA,ZERO,ZERO),(A,A,ZERO,B)],
      [(B,B,ZERO,AA),(ZERO,B,A,A)],
      [(ZERO,AA,B,B),(A,A,ZERO,B)],
      [(ZERO,ZERO,ZERO,AA),(ZERO,B,A,A)]]
UP=[(B,AA),(AA,B),(B,AA),(AA,B)]

def collisions(P,Q,x,y):
    # Anchoring a placement of Q inside any of these boxes intersects P.
    rr=[]
    for l,r,d,u in P:
        for L,R,D,U in Q:
            rr.append((plus(x,minus(l,R)),plus(x,minus(r,L)),
                       plus(y,minus(d,U)),plus(y,minus(u,D))))
    return rr

def within(x,y,box):
    l,r,d,u=box
    return conj((le(l,x),le(x,r),le(d,y),le(y,u)))

def assertions(placements):
    joint=[within(x,y,(ZERO,UP[t][0],ZERO,UP[t][1])) for t,x,y in placements]
    for i,(r,x,y) in enumerate(placements):
        for s,u,v in placements[:i]:
            joint.extend(neg(within(x,y,b)) for b in collisions(ARMS[s],ARMS[r],u,v))
    for t,(X,Y) in enumerate(UP):
        boxes=[]
        for r,x,y in placements:boxes.extend(collisions(ARMS[r],ARMS[t],x,y))
        if DUAL:
            xs=list(dict.fromkeys([X]+[minus(l,ONE) for l,r,d,u in boxes]))
            ys=list(dict.fromkeys([Y]+[minus(d,ONE) for l,r,d,u in boxes]))
        else:
            xs=list(dict.fromkeys([ZERO]+[plus(r,ONE) for l,r,d,u in boxes]))
            ys=list(dict.fromkeys([ZERO]+[plus(u,ONE) for l,r,d,u in boxes]))
        # If any integer point is uncovered, move to the smallest integer
        # coordinates in that arrangement cell. Starts of coverage boxes
        # cannot expose an uncovered point, so only 0 and end+1 are needed.
        for x,y in itertools.product(xs,ys):
            joint.append(f'(=> {within(x,y,(ZERO,X,ZERO,Y))} {disj(within(x,y,b) for b in boxes)})')
    return joint

def load_z3():
    # libz3 from the system (soname libz3.so.4) or from the z3-solver wheel.
    names=['libz3.so.4','libz3.so']
    try:
        import z3,os
        names.insert(1,os.path.join(os.path.dirname(z3.__file__),'lib','libz3.so'))
    except ImportError:
        pass
    for name in names:
        try:return C.CDLL(name)
        except OSError:pass
    raise OSError('libz3 not found: install z3-solver or the system libz3')

def solver(data,ms):
    z=load_z3()
    P=C.c_void_p
    def f(name,res,*args):
        fun=getattr(z,name)
        fun.restype=res
        fun.argtypes=args
        return fun
    cfg=f('Z3_mk_config',P)()
    f('Z3_set_param_value',None,P,C.c_char_p,C.c_char_p)(cfg,b'timeout',str(ms).encode())
    ctx=f('Z3_mk_context',P,P)(cfg)
    f('Z3_del_config',None,P)(cfg)
    s=f('Z3_mk_solver',P,P)(ctx)
    f('Z3_solver_inc_ref',None,P,P)(ctx,s)
    f('Z3_solver_from_string',None,P,P,C.c_char_p)(ctx,s,data.encode())
    code=f('Z3_solver_check',C.c_int,P,P)(ctx,s)
    details=''
    if code==1:
        m=f('Z3_solver_get_model',P,P,P)(ctx,s)
        details=f('Z3_model_to_string',C.c_char_p,P,P)(ctx,m).decode()
    if code==0:
        details=f('Z3_solver_get_reason_unknown',C.c_char_p,P,P)(ctx,s).decode()
    f('Z3_solver_dec_ref',None,P,P)(ctx,s)
    f('Z3_del_context',None,P)(ctx)
    return code,details

def query(domain,joint,vars):
    return '(set-logic QF_LIA)\n'+''.join(f'(declare-const {v} Int)\n' for v in ['a','b']+vars)+''.join(f'(assert {c})\n' for c in [le(ONE,A),le(ONE,B),domain]+joint)

def checked(name,inp,ms):
    if ARTIFACTS:
        ARTIFACTS.mkdir(parents=True,exist_ok=True)
        (ARTIFACTS/(name+'.smt2')).write_text(inp+'(check-sat)\n')
    code,detail=solver(inp,ms)
    print(name,code,detail,flush=True)
    if code!=-1:
        raise RuntimeError(f'{name} did not verify (solver code {code})')

def lower(t,ms):
    tall2='(and (> b a) (or (and (> b (+ a a 1)) (<= b (+ a a a))) (> b (+ a a a a 1))))'
    tall3='(and (> b a) (> b (+ a a a a a a 2)))'
    rdomain={
        1:'true',
        2:disj(('(and (>= a b) (> (+ a a) (+ b b b 1)))',tall2)),
        3:disj(('(and (>= a b) (> a (+ b b 1)))',tall3)),
    }[t]
    for tail in itertools.combinations_with_replacement(range(4),t-1):
        vv=[v for i in range(t) for v in [f'x{i}',f'y{i}']]
        rr=(0,)+tail
        inp=query(rdomain,assertions([(r,*vv[2*i:2*i+2]) for i,r in enumerate(rr)]),vv)
        checked('lower-'+''.join(map(str,rr)),inp,ms)

def upper(ms):
    Am=minus(A,ONE)
    Ap=plus(A,ONE)
    C=plus(minus(B,A),ONE)
    AAA=plus(A,A,A)
    AAAA=plus(A,A,A,A)
    am=minus(A,ONE)
    ap=plus(A,ONE)
    aap=plus(A,A,ONE)
    aaap=plus(A,A,A,ONE)
    aaaapp=plus(A,A,A,A,'2')
    for name,domain,placements in [
      ('diagonal','(= a b)',[(0,ZERO,B),(1,plus(B,ONE),B)]),
      ('two_wide','(and (> a b) (<= (+ a a) (+ b b b 1)))',
       [(0,ZERO,B),(2,B,minus(AA,B))]),
      ('three_wide','(and (> (+ a a) (+ b b b 1)) (<= a (+ b b 1)))',
       [(1,minus(minus(AA,plus(B,B)),ONE),ZERO),(3,B,B),(1,minus(AA,B),ZERO)]),
      ('two_tall_low','(and (> b a) (< b (+ a a)))',
       [(0,minus(B,A),A),(2,A,ap)]),
      ('two_b_2a','(= b (+ a a))',
       [(0,A,am),(1,ONE,B)]),
      ('two_b_2a1','(= b (+ a a 1))',
       [(0,A,am),(1,A,B)]),
      ('two_tall_high','(and (>= b (+ a a a 1)) (<= b (+ a a a a 1)))',
       [(0,A,AA),(2,minus(B,A),ZERO)]),
      ('three_tall_low','(and (>= b (+ a a 2)) (<= b (+ a a a)))',
       [(0,A,A),(2,am,ap),(0,aap,AA)]),
      ('three_4a2','(= b (+ a a a a 2))',
       [(1,A,aap),(1,ZERO,A),(1,ZERO,plus(A,A,A,'2'))]),
      ('three_tall_mid','(and (>= b (+ a a a a 3)) (<= b (+ a a a a a 2)))',
       [(0,A,AA),(2,aaap,ZERO),(0,aaaapp,AA)]),
      ('three_tall_high','(and (>= b (+ a a a a a 3)) (<= b (+ a a a a a a 2)))',
       [(0,A,AA),(2,aaap,ZERO),(0,minus(B,A),AA)]),
      ('four_wide','(>= a b)',
       [(0,ZERO,minus(B,ONE)),(1,plus(minus(AA,B),ONE),ZERO),(2,B,plus(minus(AA,B),ONE)),(3,minus(B,ONE),B)]),
      ('four_tall','(> b a)',
       [(0,ZERO,am),(1,ap,ZERO),(2,B,ap),(3,am,B)]),
    ]:
        inp=query(domain,[neg(conj(assertions(placements)))],[])
        checked('upper-'+name,inp,ms)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('mode',choices=['upper','1','2','3'])
    p.add_argument('--ms',type=int,default=30000)
    p.add_argument('--dual',action='store_true')
    p.add_argument('--artifacts',type=Path)
    args=p.parse_args()
    DUAL=args.dual
    ARTIFACTS=args.artifacts
    if args.mode=='upper':upper(args.ms)
    else:lower(int(args.mode),args.ms)
