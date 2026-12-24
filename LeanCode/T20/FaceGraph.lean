import T20.FaceQueueFactors
import T20.PairRuns
namespace T20.FaceGraph
open Routing
noncomputable section

structure Mesh where
  mask : Nat
  faces : Nat
  ends : Nat
  rankId : Nat
  inverse : Nat
def left (m : Mesh) (e : Nat) := bytes m.ends (2*e) 1
def right (m : Mesh) (e : Nat) := bytes m.ends (2*e+1) 1
def vertex (m : Mesh) (f a : Nat) := bytes m.faces (9*f+a) 1
def edge (m : Mesh) (o : Nat) := bytes m.faces (9*(o/3)+3+o%3) 1
def side (m : Mesh) (o : Nat) := bytes m.faces (9*(o/3)+6+o%3) 1
def third (m : Mesh) (o : Nat) := vertex m (o/3) (o%3)
def inv (m : Mesh) (e s : Nat) := bytes m.inverse (2*e+s) 1
def adj (m : Mesh) (i j : Nat) := (Pair.adj m.mask i).testBit j
def pairNo (m : Mesh) (e : Nat) := Pair.rankOf (left m e) (right m e)
def faceNo (m : Mesh) (f : Nat) := 400*vertex m f 0+20*vertex m f 1+vertex m f 2

def edgeOK (m : Mesh) (e : Nat) := CAP.frcN (left m e) fun i => CAP.frcN (right m e) fun j =>
  CAP.frcN (inv m e 0) fun o => CAP.frcN (inv m e 1) fun p =>
  CAP.frcN (third m o) fun k => CAP.frcN (third m p) fun l =>
    i<j && j<20 && o<p && p<108 && k != l && bytes m.rankId (Pair.rankOf i j) 1 == e+1 &&
    (e+1==54 || Pair.rankOf i j<pairNo m (e+1)) &&
    edge m o==e && side m o==0 && edge m p==e && side m p==1 &&
    Pair.adj m.mask i &&& Pair.adj m.mask j == ((1 <<< k) ||| (1 <<< l))
def pairOK (m : Mesh) (h : Nat) := CAP.frcN (Pair.firstLabel h) fun i => CAP.frcN (Pair.secondLabel h) fun j =>
  CAP.frcN (bytes m.rankId h 1) fun e =>
    if e=0 then !(adj m i j) else e≤54 && adj m i j && left m (e-1)==i && right m (e-1)==j
def faceOK (m : Mesh) (f : Nat) :=
  vertex m f 2 < vertex m f 1 && vertex m f 1 < vertex m f 0 && vertex m f 0 < 20 &&
  (f+1==36 || faceNo m f<faceNo m (f+1))
def occurrenceOK (m : Mesh) (o : Nat) := CAP.frcN (o/3) fun f => CAP.frcN (o%3) fun a =>
  CAP.frcN (vertex m f ((a+1)%3)) fun i => CAP.frcN (vertex m f ((a+2)%3)) fun j =>
  CAP.frcN (edge m o) fun e => CAP.frcN (side m o) fun s =>
    e<54 && s<2 && inv m e s==o && left m e==min i j && right m e==max i j

def check (m : Mesh) := CAP.frcN m.mask fun mat => CAP.frcN m.faces fun fs =>
  CAP.frcN m.ends fun ends => CAP.frcN m.rankId fun ids => CAP.frcN m.inverse fun invs =>
    let v : Mesh := ⟨mat,fs,ends,ids,invs⟩
    Pair.walkPairs (edgeOK v) 54 0 && Pair.walkPairs (pairOK v) 190 0 && Pair.walkPairs (faceOK v) 36 0 && Pair.walkPairs (occurrenceOK v) 108 0

structure Bank where
  block : Block
  offset : Nat
  faces : Nat
  ends : Nat
  rankIds : Nat
  inverse : Nat
def row (b : Bank) (i : Nat) :=
  let k := bytes b.offset i 1
  Mesh.mk (bytes b.block.masks (80*i) 80) (bytes b.faces (324*k) 324) (bytes b.ends (108*k) 108) (bytes b.rankIds (190*k) 190) (bytes b.inverse (108*k) 108)
def meshAt (b : Bank) (i : Nat) := bytes b.block.routes i 1 != 1 || check (row b i)
end
end T20.FaceGraph
