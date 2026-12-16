"""Replay a chain of product cuts and both children of every interval split."""
from collections import Counter
import argparse
from pathlib import Path
import json
import domain
from domain import Box, knots, setup_check, ROOT
import numpy as np


class Result:
    def __init__(self,index,verbose=False):
        self.b = Box(index)
        self.index = index
        self.verbose = verbose
        self.margin = None
        self.count = Counter()
        self.depth = 0
        self.pending = []

    def prove(self, data, offset, C, n):
        witness = np.frombuffer(data, dtype="<i4", count=952, offset=offset).copy()
        excess = self.b.check(witness, C, n=n)
        assert excess > 0, (self.index, offset, n, excess)
        self.margin = excess if self.margin is None else min(excess, self.margin)
        return offset + 3808

    def prefix(self, file):
        data = Path(file).read_bytes()
        assert data[:34] == self.b.row+b"\n"
        C = self.b.initial()
        pos = 34
        while pos < len(data):
            i, side, cut = data[pos:pos+3]
            assert 0 <= i < 54 and side in (0,1) and C[i,0] < cut < C[i,1]
            trial = C.copy()
            trial[i,side] = cut
            pos = self.prove(data, pos+3, trial, 64)
            orbit = self.b.orbit(C, i)
            assert i in orbit
            C[orbit,1-side] = cut
            self.count["cuts"] += 1
        assert pos == len(data)
        print("Row", self.index, "accepted cuts", self.count["cuts"],
              "hull edges forced into contact", int((C[:,0]>=16).sum()), flush=True)
        if self.verbose:
            meta = json.loads((ROOT/"day/core.json").read_text())
            perm = meta["records"][str(self.index)]["reference_to_row"]
            assert sorted(perm)==list(range(20))
            for i,(a,b) in enumerate(self.b.E):
                u,v = sorted([perm.index(a),perm.index(b)])
                print(self.index, i, u, v, knots[C[i,0]], knots[C[i,1]])
        return C

    def subtree(self, data, pos, C):
        def visit(box, level):
            nonlocal pos
            self.depth = max(level,self.depth)
            tag = data[pos:pos+1]
            pos += 1
            if tag == b"B":
                i, cut = data[pos:pos+2]
                pos += 2
                assert i<54 and box[i,0] < cut < box[i,1]
                for side in (1,0):
                    child = box.copy()
                    child[i,side] = cut
                    visit(child,level+1)
            elif tag in (b"L",b"H"):
                n = 64 if tag==b"L" else 128
                pos = self.prove(data, pos, box, n)
                self.count[n] += 1
            else:
                assert tag == b"O"
                pos += 3808
                self.count["open"] += 1
                self.pending.append(box)

        visit(C,0)
        return pos

    def tree(self, file, C, paired=None):
        data = Path(file).read_bytes()
        pos = self.subtree(data,0,C)
        assert pos == len(data)
        if paired:
            data = Path(paired).read_bytes()
            unresolved = self.pending
            self.pending = []
            pos = self.count["open"] = 0
            cases = intersections(self.b, C, unresolved)
            for i,j,cuts in cases:
                pos=self.subtree(data,pos,cuts)
            assert pos==len(data)
            print("Orbit intersections",len(unresolved),"initial boxes,",len(cases),"representatives",flush=True)
        print("Checked",self.index,"64-bin leaves",self.count[64],"128-bin leaves",self.count[128],
              "open",self.count["open"],"depth",self.depth,"least excess numerator",self.margin,
              "over",10**9*2**36,flush=True)
        if self.count["open"] == 0:
            print("PASS whole hull", self.index, flush=True)
        return self.count["open"]

def intersections(b,C,unresolved):
    I = np.arange(54)
    g, = [g for g in b.group if not np.array_equal(g,I)]
    assert np.array_equal(g[g],I) and np.array_equal(C[g],C)
    cases = []
    for i,c in enumerate(unresolved):
        for j in range(i,len(unresolved)):
            d = unresolved[j][g]
            e = np.maximum(c[:,0],d[:,0])
            f = np.minimum(c[:,1],d[:,1])
            if np.all(e<f):
                cases.append((i,j,np.column_stack((e,f))))
    return cases


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("index",type=int)
    parser.add_argument("cuts",type=Path)
    parser.add_argument("tree",type=Path,nargs="?")
    parser.add_argument("--verbose",action="store_true")
    parser.add_argument("--paired",type=Path)
    parser.add_argument("--partial",action="store_true",help="allow and count unresolved boxes")
    args = parser.parse_args()
    setup_check(128 if args.tree else 64)
    result = Result(args.index,args.verbose)
    C = result.prefix(args.cuts)
    if args.tree:
        left = result.tree(args.tree,C,args.paired)
        if not args.partial:
            assert left == 0, "Incomplete proof tree"


if __name__=="__main__":
    main()
