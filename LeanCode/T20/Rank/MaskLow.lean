import T20.Rank.MaskBase
import T20.FaceWidePanel8X0
import T20.FaceWidePanel16X0
import T20.FaceWidePanel16X1
import T20.FaceWidePanel32X0
import T20.FaceWidePanel32X1
import T20.FaceWidePanel32X2
import T20.FaceWidePanel32X3
import T20.FaceWidePanel64X0
import T20.FaceWidePanel64X1
import T20.FaceWidePanel64X2
import T20.FaceWidePanel64X3
import T20.FaceWidePanel64X4
import T20.FaceWidePanel64X5
import T20.FaceWidePanel64X6
import T20.FaceWidePanel64X7
namespace T20.Rank.Traverse
open FaceTile FacePlan
noncomputable section

open Bulk Tile FaceBinning FaceWide
def bands8 (x : Fin 1) : Strip layer8 1 x.val :=
  match x with
  | ⟨0,_⟩ => strip wide8x0
  | ⟨q+1,h⟩ => False.elim (by omega)

def bands16 (x : Fin 2) : Strip layer16 2 x.val :=
  match x with
  | ⟨0,_⟩ => strip wide16x0
  | ⟨1,_⟩ => strip wide16x1
  | ⟨q+2,h⟩ => False.elim (by omega)

def bands32 (x : Fin 4) : Strip layer32 4 x.val :=
  match x with
  | ⟨0,_⟩ => strip wide32x0
  | ⟨1,_⟩ => strip wide32x1
  | ⟨2,_⟩ => strip wide32x2
  | ⟨3,_⟩ => strip wide32x3
  | ⟨q+4,h⟩ => False.elim (by omega)

def bands64 (x : Fin 8) : Strip layer64 8 x.val :=
  match x with
  | ⟨0,_⟩ => strip wide64x0
  | ⟨1,_⟩ => strip wide64x1
  | ⟨2,_⟩ => strip wide64x2
  | ⟨3,_⟩ => strip wide64x3
  | ⟨4,_⟩ => strip wide64x4
  | ⟨5,_⟩ => strip wide64x5
  | ⟨6,_⟩ => strip wide64x6
  | ⟨7,_⟩ => strip wide64x7
  | ⟨q+8,h⟩ => False.elim (by omega)

def bands (d : Level) : (x : Fin (2^d.val)) → Strip (low d) (2^d.val) x.val :=
  match d with
  | ⟨0,_⟩ => bands8
  | ⟨1,_⟩ => bands16
  | ⟨2,_⟩ => bands32
  | ⟨3,_⟩ => bands64
  | ⟨q+4,h⟩ => False.elim (by omega)

def table (l : Level) (p : Position) : Kernel.Table := by
  let w := 2^l.val
  have hn : 0 < w := Nat.two_pow_pos _
  let x : Fin w := ⟨p.x%w,Nat.mod_lt _ hn⟩
  exact (bands l x).data (p.y*w+p.z)

theorem table_ok {l : Level} {p : Position} (h : LowPos l.val p) :
    Backed (low l) p (table l p) := by
  let x : Fin (2^l.val) := ⟨p.x,h.1⟩
  have eq : (⟨p.x % 2^l.val,Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2^l.val)) = x :=
    Fin.ext (Nat.mod_eq_of_lt h.1)
  have v : table l p = (bands l x).data (p.y * 2^l.val+p.z) :=
    congrArg (fun z => (bands l z).data (p.y * 2^l.val+p.z)) eq
  rw [v]
  exact (bands l x).bind p.y p.z h.2.1 h.2.2

#print axioms table_ok
end
end T20.Rank.Traverse
