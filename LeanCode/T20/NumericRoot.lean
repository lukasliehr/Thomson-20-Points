import T20.NumericGeometry
import Mathlib.Tactic.Linarith
namespace T20.Numeric
open CAP.Interval
set_option maxRecDepth 80000
set_option maxHeartbeats 12000000

def spec : ℕ → ℕ × ℕ × Bool
  | 0 => (1,0,false) | 1 => (2,2,false) | 2 => (0,0,true) | 3 => (1,2,true)
  | 4 => (3,0,true) | 5 => (0,2,false) | 6 => (2,0,false) | 7 => (0,2,true)
  | 8 => (1,2,false) | 9 => (1,0,true) | 10 => (0,1,true) | 11 => (1,1,true)
  | 12 => (2,2,true) | 13 => (3,0,false) | 14 => (0,1,false) | 15 => (2,0,true)
  | 16 => (2,1,true) | 17 => (2,1,false) | 18 => (1,1,false) | _ => (0,0,false)

/-- First or second derivative of each labelled row in its active parameter. -/
noncomputable def drow (p : Fin 3 → Value) (i : ℕ) (second : Bool) : V3 :=
  let (k,j,s) := spec i
  let z := Value.nat 0
  let one := Value.nat 1
  let e := if s then one else z.sub one
  let t := if k = 0 then p 0 else if k = 1 then p 1 else p 2
  let ri := (one.sub (t.mul t)).sqrt.inv
  let dr := if second then z.sub ((ri.mul ri).mul ri) else z.sub (t.mul ri)
  let dz := if second then z else e
  if k = 0 then rot j (dr.mul (Value.rat 1 2)) (((Value.nat 3).sqrt).mul (dr.mul (Value.rat 1 2))) dz
  else if k = 1 then rot j dr z dz
  else if k = 2 then rot j (if second then z else one) (e.mul dr) z
  else (z,z,z)

def active (i : ℕ) : Fin 3 := if (spec i).1 = 0 then 0 else if (spec i).1 = 1 then 1 else 2

noncomputable def dt (p : Fin 3 → Value) (i j k : ℕ) : Value :=
  (if (active i).val = k then gram (drow p i false) (rows p j) else Value.nat 0).add
    (if (active j).val = k then gram (rows p i) (drow p j false) else Value.nat 0)

noncomputable def ddt (p : Fin 3 → Value) (i j k l : ℕ) : Value :=
  let a := (active i).val
  let b := (active j).val
  let q := gram (drow p i false) (drow p j false)
  let z := Value.nat 0
  let u := if a = k ∧ a = l then gram (drow p i true) (rows p j) else z
  let v := if b = k ∧ b = l then gram (rows p i) (drow p j true) else z
  ((u.add v).add (if a = k ∧ b = l then q else z)).add (if b = k ∧ a = l then q else z)

noncomputable def pairSum (g : ℕ → ℕ → Value) : Value :=
  (List.range 19).foldl (fun s i => (List.range (19-i)).foldl (fun a b => a.add (g i (i+b+1))) s) (Value.nat 0)

noncomputable def grad (p : Fin 3 → Value) (k : ℕ) : Value := pairSum fun i j =>
  let f := charge p i j
  ((f.mul f).mul f).mul (dt p i j k)

noncomputable def hess (p : Fin 3 → Value) (k l : ℕ) : Value := pairSum fun i j =>
  let f := charge p i j
  let f2 := f.mul f
  let f3 := f2.mul f
  ((((Value.nat 3).mul (f3.mul f2)).mul (dt p i j k)).mul (dt p i j l)).add ((ddt p i j k l).mul f3)

noncomputable def seedValue (i : Fin 3) : Value := Value.rat (seedNum i) seedDen

noncomputable def wideValue (i : Fin 3) (x : ℝ) (hl : (lowerMilli i : ℝ)/1000 ≤ x)
    (hu : x ≤ ((lowerMilli i + 1 : ℕ) : ℝ)/1000) : Value :=
  ⟨hullB precision offset (lowerMilli i) 1000, x, hullB_sound precision offset (lowerMilli i) 1000 hl hu⟩

noncomputable def wideNominal (i : Fin 3) : Value := wideValue i ((lowerMilli i : ℝ)/1000) le_rfl (by push_cast; linarith)

noncomputable def shiftedPivots (p : Fin 3 → Value) : Value × Value × Value :=
  let a := (hess p 0 0).sub (Value.nat 1)
  let b := hess p 1 0
  let c := hess p 2 0
  let d := (hess p 1 1).sub (Value.nat 1)
  let e := hess p 2 1
  let f := (hess p 2 2).sub (Value.nat 1)
  let u := b.mul a.inv
  let v := c.mul a.inv
  let d' := d.sub (u.mul b)
  let e' := e.sub (v.mul b)
  (a,d',(f.sub (v.mul c)).sub ((e'.mul d'.inv).mul e'))

theorem gradientChecks (k : Fin 3) :
    let b := Value.rat 1 (2*10^104)
    let g := grad seedValue k.val
    ((Value.nat 0).sub b).ltTest g && g.ltTest b := by
  fin_cases k <;> decide +kernel

theorem pivotChecks :
    let (a,b,c) := shiftedPivots wideNominal
    (Value.nat 0).ltTest a && (Value.nat 0).ltTest b && (Value.nat 0).ltTest c := by decide +kernel

#print axioms gradientChecks
#print axioms pivotChecks
abbrev rowSpec := spec
end T20.Numeric
