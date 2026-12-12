"""Compare independent sets with all maximal matchings of the port graph.

The search counts all guard completions using disjoint local neighbourhoods.
It tests both possible statuses of every guard, including leaving it alone.
"""
from collections import Counter
from itertools import combinations, product
from math import prod
import json

if not __debug__:
    raise SystemExit("Run without Python optimization.")


def independent(v,edges):
    return {mask for mask in range(1<<v)
            if all(not (mask>>i&1 and mask>>j&1) for i,j in edges)}


def frame(v,edges):
    # The two endpoint ports are numbered 0 and 1, the private one 2.
    k=v+len(edges)
    H=set()
    for e,(x,y) in enumerate(edges):
        s=k+3*e
        H.update([(x,s),(y,s+1),(v+e,s),(v+e,s+1),(v+e,s+2)])
    return k+3*len(edges),k,H


def count(v,edges,stats):
    n,k,H=frame(v,edges)
    V=range(v)
    A=[tuple(sorted(j for i,j in H if i==x)) for x in range(k)]
    assert all(A)
    assert len(set().union(*(set(r) for r in A[v:])))==sum(map(len,A[v:]))
    # Variable-port choices are explicit, not recovered from a prescribed set.
    result=Counter()
    for f in product(*[(None,)+A[i] for i in V]):
        busy={j for j in f if j is not None}
        if len(busy)!=sum(j is not None for j in f):
            continue
        free=sum(1<<i for i in V if f[i] is None)
        required=set().union(*(set(A[i]) for i in V if f[i] is None))
        stats['variable_placements']+=1
        ways=1
        for x in range(v,k):
            # With f fixed, every as-yet-undominated edge touches one of
            # this guard's three ports. Different guards have disjoint ports.
            avail=set(A[x])-busy
            must=avail & required
            choices=0
            for j in [None,*avail]:
                # An uncovered guard misses every unused neighbouring column.
                if j is None and avail: continue
                if must-{j}: continue
                choices+=1
            if not choices:
                ways=0
                break
            assert avail  # no surviving placement can leave a guard lonely
            ways*=choices
        if ways:
            result[free]+=ways
            assert 2*(k-free.bit_count())<=n
    expected=independent(v,edges)
    assert set(result)==expected
    best=max(mask.bit_count() for mask in expected)
    if max(map(len,A[:v]))<=3:
        assert n<=28*best
        stats['subcubic_instances']+=1
    # Independently enumerate the Cartesian product for tiny inputs.
    if v<=3:
        direct=Counter()
        for f in product(*[(None,)+a for a in A]):
            busy={j for j in f if j is not None}
            if len(busy)!=sum(j is not None for j in f):
                continue
            if all(f[i] is not None or j in busy for i,j in H):
                assert all(j is not None for j in f[v:])
                direct[sum(1<<i for i in V if f[i] is None)]+=1
        assert direct==result
        stats['cartesian_graphs']+=1
    stats['graphs']+=1
    stats['maximal_matchings']+=sum(result.values())
    stats['independent_sets']+=len(expected)
    return result


def main():
    stats=Counter()
    for v in range(2,6):
        possible=list(combinations(range(v),2))
        for mask in range(1<<len(possible)):
            edges=[e for t,e in enumerate(possible) if mask>>t&1]
            if len({i for e in edges for i in e})==v:
                count(v,edges,stats)
    print(json.dumps(dict(stats),indent=2,sort_keys=True))


if __name__=='__main__':
    main()

