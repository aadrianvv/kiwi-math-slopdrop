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
ARMS=[[(ZERO,A,ZERO,ZERO),(ZERO,ZERO,ZERO,B)],
      [(ZERO,B,ZERO,ZERO),(B,B,ZERO,A)],
      [(ZERO,A,B,B),(A,A,ZERO,B)],
      [(ZERO,B,A,A),(ZERO,ZERO,ZERO,A)]]
UP=[(B,A),(A,B),(B,A),(A,B)]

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
    return '(set-logic QF_LIA)\n'+''.join(f'(declare-const {v} Int)\n' for v in ['a','b']+vars)+''.join(f'(assert {c})\n' for c in [le(ONE,A),le(A,B),domain]+joint)

def checked(name,inp,ms):
    if ARTIFACTS:
        ARTIFACTS.mkdir(parents=True,exist_ok=True)
        (ARTIFACTS/(name+'.smt2')).write_text(inp+'(check-sat)\n')
    code,detail=solver(inp,ms)
    print(name,code,detail,flush=True)
    if code!=-1:
        raise RuntimeError(f'{name} did not verify (solver code {code})')

def lower(t,ms):
    rdomain={
        1:'true',
        2:conj((lt(plus(A,ONE),B),neg('(and (= a 1) (= b 3))'))),
        3:conj((lt(plus(A,A,'2'),B),neg('(and (= a 1) (= b 5))'))),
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
    for name,domain,placements in [
      ('diagonal','(= a b)',[(1,ZERO,B),(1,ONE,ZERO)]),
      ('plus1','(= b (+ a 1))',[(1,ZERO,B),(1,ZERO,ZERO)]),
      ('exception13','(and (= a 1) (= b 3))',[(0,ONE,ZERO),(2,'2',ONE)]),
      ('exception15','(and (= a 1) (= b 5))',[(1,ZERO,ONE),(2,'5',ONE),(3,ZERO,'3')]),
      ('interior3','(and (<= (+ a 2) b) (<= b (+ a a 1)) (not (and (= a 1) (= b 3))))',
       [(1,ZERO,A),(1,A,Am),(3,A,B)]),
      ('boundary3','(= b (+ a a 2))',[(1,ZERO,Ap),(1,A,A),(1,ZERO,B)]),
      ('pinwheel4','(>= b (+ a a 3))',
       [(1,ZERO,Am),(2,C,ZERO),(3,A,C),(0,Am,A)]),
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
