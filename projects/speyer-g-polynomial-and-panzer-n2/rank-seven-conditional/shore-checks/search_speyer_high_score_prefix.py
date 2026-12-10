#!/usr/bin/env python3
"""Highest-score coloop certificates. Input JSON: columns and exterior index lists."""
import functools
import json
import sys

def binspan(xs):
    a=1
    for v in xs:
        if (a>>v)&1: continue
        a |= sum(1<<(j^v) for j in range(a.bit_length()) if (a>>j)&1)
    return a

def bits(a):
    while a:
        b=a&-a
        yield b.bit_length()-1
        a^=b

def certify(columns, supports, node_limit=100000, eligible=None):
    if eligible is None:eligible=set(range(len(columns)))
    masks=sorted(set(sum(1<<j for j in s) for s in supports))
    nq=len(masks)
    @functools.lru_cache(maxsize=250000)
    def span(mask):return binspan(columns[j] for j in bits(mask))
    full=[span(s) for s in masks]
    kills=[sum(1<<i for i,s in enumerate(masks) if not (s>>j)&1 and (full[i]>>v)&1)
           for j,v in enumerate(columns)]
    occ=[sum(1<<i for i,s in enumerate(masks) if (s>>j)&1) for j in range(len(columns))]
    steps=0
    @functools.lru_cache(maxsize=100000)
    def recur(hi,active):
        nonlocal steps
        if not active:return ()
        steps+=1
        if steps>node_limit:return None
        cand=sorted(((active&ks).bit_count(),j) for j,ks in enumerate(kills) if j in eligible and active&ks and not (hi>>j)&1)
        for _,j in reversed(cand):
            left=active&~kills[j]
            hh=hi|(1<<j)
            if any(span(masks[i]&~hh)!=full[i] for i in bits(left&occ[j])):continue
            u=recur(hh,left)
            if u is not None:return (j,)+u
        return None
    return recur(0,(1<<nq)-1),steps

if __name__=="__main__":
    J=json.load(sys.stdin if len(sys.argv)<2 else open(sys.argv[1]))
    a,k=certify(J["columns"],J["exteriors"],J.get("node_limit",100000))
    print(json.dumps({"high_prefix_indices":a,
                      "high_prefix_columns":None if a is None else [J["columns"][j] for j in a],
                      "search_states":k}))
