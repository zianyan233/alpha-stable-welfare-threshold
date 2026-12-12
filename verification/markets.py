"""Exhaust all oriented bipartite high graphs, and every full market matching.

All arithmetic in the tables is exact. Independent tests:
(1) direct blocking inequalities on both valuation arrays, including unmatched;
(2) fixed-point and maximality conditions on the selected high arcs;
(3) predicted values and multiplicities from the high graph alone.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations
from math import factorial, lcm
import json

if not __debug__:
    raise SystemExit("Run without Python optimization.")

GRID = [(F(1), F(1, 2) + F(1, 10**12)),
        (F(1), F(3, 4)),
        (F(1, 3), F(1, 4) + F(1, 10**12)),
        (F(2, 7), F(1) - F(1, 10**12)),
        (F(1, 7), F(1))]


def arrays(n, k, H, mu, a):
    """First k sites designate left originals. The column value is indexed [i][j]."""
    beta = (1/(1+mu) + a/mu)/2
    r = mu*beta
    P = beta+r
    s = min(P-1, a*r)/2
    d = min(a-r, s, (1-a)*s, 1-a)/8
    assert (1+s<P and r+4*d<a and s+2*d<a*r and a*(s+2*d)<=s and
            a*(1+2*d)<=1 and 0<s and (d>0)==(a<1))
    unit = d/(n+1)
    # Deliberately reverse the labelling relative to the graph.
    t = [unit*(n-i-1) for i in range(n)]
    M = lcm(*[x.denominator for x in [s, beta, r, unit, 4*unit/(1+mu), 4*unit*mu/(1+mu)]])
    def z(y):
        assert (y*M).denominator == 1
        return int(y*M)
    v, w, rank = [[([0]*n) for _ in range(n)] for _ in range(3)]
    for i in range(n):
        for j in range(n):
            if i==j:
                large = beta+4*t[i]/(1+mu)
                small = mu*large
                x,y = (small,large) if i<k else (large,small)
            else:
                x=y=(1 if (i,j) in H else s)+t[i]+t[j]
            assert min(x,y)>0 and min(x,y)>=mu*max(x,y)
            if i==j:
                assert min(x,y)==mu*max(x,y)
            v[i][j],w[i][j],rank[i][j]=z(x),z(y),z(min(x,y))
    for M1,M2 in [(v,rank),(zip(*w),zip(*rank))]:
        for row,key in zip(M1,M2):
            if a<1:
                assert len(set(row))==n
            for i,j in combinations(range(n),2):
                assert (row[i]<row[j])==(key[i]<key[j])
                assert (row[j]<row[i])==(key[j]<key[i])
    return v,w,z(sum(P+4*x for x in t)),z(2*(P-1-s))


def masks(v,w,a):
    """Bit (i*n+j) iff endpoint strictly wants that deviation from current edge."""
    n=len(v)
    R=range(n)
    p,q=a.numerator,a.denominator
    left=[[sum(1<<(i*n+y) for y in R if q*v[i][j]<p*v[i][y])
           for j in R] for i in R]
    right=[[sum(1<<(x*n+j) for x in R if q*w[i][j]<p*w[x][j])
            for j in R] for i in R]
    return left,right


def maximal(H):
    for h in range(len(H)+1):
        for selected in combinations(sorted(H),h):
            if any(len(set(z))!=h for z in zip(*selected)):
                continue
            used={z for e in selected for z in e}
            if all(i in used or j in used for i,j in H):
                yield selected


def check(n,k,H,mu,a,perms,stats):
    v,w,base,cost=arrays(n,k,H,mu,a)
    L,R=masks(v,w,a)
    assert cost>0
    expected={s:factorial(len(s)) for s in maximal(H)}
    found=Counter()
    sites=range(n)
    for perm in perms:
        # Direct test, not using ranks or the claimed structural reduction.
        l=r=0
        for i,j in enumerate(perm):
            l |= L[i][j]
            r |= R[i][j]
        stable = (l & r)==0
        # Check the opposite test on every matching, including unstable ones.
        s=tuple((i,perm[i]) for i in range(k) if (i,perm[i]) in H)
        structural=(s in expected and sum(i!=j for i,j in enumerate(perm))==2*len(s))
        assert stable==structural
        if stable:
            assert sum(v[i][j]+w[i][j] for i,j in enumerate(perm))==base-cost*len(s)
            found[s]+=1
    assert found==expected
    stats['markets']+=1
    stats['all_permutations']+=len(perms)
    stats['stable_permutations']+=sum(found.values())
    stats['maximal_high_matchings']+=len(found)
    if a<1: stats['strict_markets']+=1


def partial(n,stats):
    k=n//2
    H={(i,j) for i in range(k) for j in range(k,n)}
    for mu,a in GRID:
        v,w,_,_=arrays(n,k,H,mu,a)
        for m in range(n):
            for rows in combinations(range(n),m):
                for cols in permutations(range(n),m):
                    x=next(i for i in range(n) if i not in rows)
                    y=next(j for j in range(n) if j not in cols)
                    assert a*v[x][y]>0 and a*w[x][y]>0
                    stats['nonperfect_rejections']+=1


def main():
    stats=Counter()
    for n in range(2,7):
        perms=list(permutations(range(n)))
        partial(n,stats)
        for k in range(1,n):
            edges=[(i,j) for i in range(k) for j in range(k,n)]
            for mask in range(1<<len(edges)):
                H={e for p,e in enumerate(edges) if mask>>p&1}
                stats['oriented_bipartite_graphs']+=1
                for mu,a in GRID:
                    check(n,k,H,mu,a,perms,stats)
    print(json.dumps(dict(stats),indent=2,sort_keys=True))


if __name__=='__main__':
    main()

