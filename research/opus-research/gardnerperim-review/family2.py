from family import *
for a,N in ((10,100),(28,220),(28,260),(40,320),(40,370)):
    o=[]
    for th in (0,.5,1):
        sg,sm,_=small(matrix(prof(L(th),L(.3)),a,4,N,2*N+80,14*a)); o.append(sg*float(sm))
    print(a,N,*["%+.4e"%x for x in o],"zero at theta ~ %.3f"%(o[0]/(o[0]-o[2])),flush=True)
