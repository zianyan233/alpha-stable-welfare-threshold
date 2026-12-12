"""Direct maximum-welfare decision on full markets for three graph types.

Enumerate all perfect matchings, pruning only when a literal blocking pair
already has both assignments fixed. The coverage checksum for each instance
is N!, independent of how early such witnesses are found.
"""
from collections import Counter
from math import factorial
from incidence import count, frame
from markets import arrays, GRID, masks
import json

if not __debug__:
    raise SystemExit("Run without Python optimization.")


def direct(v,edges,mu,a):
    n,k,H=frame(v,edges)
    x,y,base,cost=arrays(n,k,H,mu,a)
    L,R=masks(x,y,a)
    scores=Counter()
    size=[0,0]
    disallowed=0
    # allowed[i][j][x]: all columns for row x consistent with i->j.
    # No candidate is removed except by column reuse or a witnessed blocker.
    allowed=[[[sum(1<<y for y in range(n) if y!=j and
                     not ((L[i][j]&R[x][y]) or (R[i][j]&L[x][y])))
               for x in range(n)] for j in range(n)] for i in range(n)]
    def match(rows,total):
        nonlocal disallowed
        if not rows:
            scores[total]+=1
            return
        i=min(rows,key=lambda x:rows[x].bit_count())
        work=rows[i]
        lost=len(rows)-work.bit_count()
        size[0]+=lost
        disallowed+=lost*factorial(len(rows)-1)
        while work:
            bit=work & -work
            work-=bit
            j=bit.bit_length()-1
            size[1]+=1
            nxt={u:d&allowed[i][j][u] for u,d in rows.items() if u!=i}
            match(nxt,total+x[i][j]+y[i][j])
    match({i:(1<<n)-1 for i in range(n)},0)
    assert disallowed+sum(scores.values())==factorial(n)
    ways=count(v,edges,Counter())
    expected=Counter()
    for free,frequency in ways.items():
        h=k-free.bit_count()
        expected[base-cost*h]+=frequency*factorial(h)
    assert expected==scores
    for threshold in range(v+2):
        target=base-cost*(k-threshold)
        assert target>0
        assert (max(scores)>=target)==any(f.bit_count()>=threshold for f in ways)
    return {'n':n,'mu':str(mu),'alpha':str(a),'covered':factorial(n),
            'literal_block_prunes':size[0],'extensions':size[1],
            'stable':sum(scores.values()),'distinct_welfares':len(scores)}


def main():
    data=[]
    for v,edges in [(2,[(0,1)]),(3,[(0,1),(1,2)]),(3,[(0,1),(1,2),(0,2)])]:
        for mu,a in GRID:
            data.append(direct(v,edges,mu,a))
    print(json.dumps(data,indent=2,sort_keys=True))


if __name__=='__main__':
    main()

