import T20.TerminalPositions
import T20.HullRelabel
import T20.FaceBinning
namespace T20.Chamber
open Routing CaseGeometry TerminalDomain
abbrev Row := Fin 2
abbrev PairId := Fin 190
def matrix (r : Row) := if r=0 then mask1 else mask2
def source (r : Row) := if r=0 then 34744 else 47496
def preCount (r : Row) := if r=0 then 23 else 10
def iterCount (r : Row) := if r=0 then 151 else 79
def count (r : Row) := preCount r+iterCount r
def groupSize (r : Row) := if r=0 then 4 else 8

structure Record where
  header : Nat
  payload : Nat
  deriving Inhabited

open Lean Elab Term in
elab "chamberSize% " p:str : term => do
  let src ← IO.FS.readBinFile p.getString
  return Lean.mkRawNatLit src.size

structure Data where
  preSize : Nat
  iterSize : Nat
  classes : Nat
  representatives : Nat
  fromRep : Nat
  classCount : Nat
  preHeader : Nat
  iterHeader : Nat
  vertices : Array Nat
  inverses : Array Nat
  images : Array Nat
  edgeIndices : Nat
  states : Array Nat
  stable : Nat
  records : Array Record
  bounds : Array (ℚ × ℚ)
  boundIds : Nat
  deriving Inhabited
end T20.Chamber
