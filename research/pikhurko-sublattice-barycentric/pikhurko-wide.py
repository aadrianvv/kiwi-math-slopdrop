"""Exact residual check for d=3, ell=1, wide facet. Python 3."""

def templates():
    for H in range(49,72):
        for a in range(11*H//36,(H+1)//2):
            for b in range(5*H//24,(H+2)//3):
                for c in range(max(H//12,11*H//12-2-a-b), b+1):
                    if b>a or a*b*c>=H*H or 42*(a+b+c)>=41*H:
                        continue
                    for x in range(1,H-1):
                        for y in range(1,H-x):
                            z=H-x-y-1
                            if not z:
                                continue
                            # Before limiting the angles, use the whole apex.
                            if any((a+q*x)//H+(b+q*y)//H+(c+q*z)//H>=q
                                   for q in range(1,H+1)):
                                continue
                            bad=False
                            for p,r in [(0,1),(1,2),(3,4),(9,10),(1,8),
                                        (1,4),(-1,10),(-1,3)]:
                                for q in range(1,17):
                                    A=r+q*(r-p)
                                    C=q*p
                                    D=r*H
                                    if (A*a+C*x)//D+(A*b+C*y)//D+(A*c+C*z)//D>=q:
                                        bad=True
                                        break
                                if bad:
                                    break
                            if not bad:
                                yield H,(a,b,c),(x,y,z)

def bad_vertex(H,L,Q):
    # It suffices to rule out coordinates strictly exceeding 96/H.
    a,b,c=L
    x,y,z=Q
    for m in range(H+1):
        # Upper bound in the required congruence class.
        U=[m*s + H*(((H-m)*(u+1)-1)//H) for u,s in zip(L,Q)]
        span=sum(U)-H+m
        angles = [(p,r) for p,r in [(1,1),(1,2),(2,1),(3,1),(4,1),
                  (5,1),(8,1),(10,1),(20,1),(50,1),(1,20),(1,10),
                  (1,5),(3,10),(2,5),(13,20),(3,4),(9,10),
                  (6,5),(3,2),(5,2),(6,1)] if p*m<=H*r]
        for i in range(0,span+1,H):
            for j in range(0,span-i+1,H):
                A=U[0]-i
                B=U[1]-j
                C=H-m-A-B
                if max(A,B,C)<=96:
                    continue
                def obstructed():
                    for p,r in angles:
                        D=r*H
                        denom=D*H
                        ax=D*x-p*A
                        by=D*y-p*B
                        cz=D*z-p*C
                        for q in range(1,H+1):
                            if ((D*a+q*ax)//denom+(D*b+q*by)//denom
                                    +(D*c+q*cz)//denom>=q):
                                return True
                    return False
                if not obstructed():
                    return m,(A,B,C)
    return None

if __name__=="__main__":
    count=0
    for H,L,Q in templates():
        k=next((k for k in range(2,H) if min(k*u%H for u in Q)>=2
                and k+sum(k*u%H for u in Q)==H),None)
        if k is None:
            raise ArithmeticError(("no center",H,L,Q))
        witness=bad_vertex(H,L,Q)
        if witness is not None:
            raise ArithmeticError(("unresolved vertex",H,L,Q,witness))
        count+=1
        print(H,L,Q,k)
    print("checked",count,"templates")

