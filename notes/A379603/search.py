def search(q, hi):
    c=q+1
    rs=[0]
    base=1
    for j in range(hi+2):
        rs=[v for r in rs for d in range(10) if ((v:=r+d*base)+c)**2//base%10>=6 and (2*v+c)//base%10<=3]
        base*=10
        n=j-1
        if n<5: continue
        bound=10**(2*n+1)
        for s in rs:
            k=s+c
            a,b=divmod(k*k,bound)
            if a==q and all(x in '6789' for x in str(b).zfill(2*n+1)):
                print('HIT',n,q,k,flush=True)
    print(q,hi,len(rs),flush=True)
for q in (2,3,22,25):search(q,20)
