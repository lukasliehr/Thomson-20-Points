import T20.NumericEnergy
import T20.NumericLocal
namespace T20.Numeric
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def at3 (x : V3) (c : ℕ) := if c = 0 then x.1 else if c = 1 then x.2.1 else x.2.2

noncomputable def singleBlock (p : Fin 3 → Value) (a b c d : ℕ) (same : Bool) : Value :=
  let x := rows p a
  let y := rows p b
  let f := charge p a b
  let f2 := f.mul f
  let f3 := f2.mul f
  let v := if same then at3 y d else at3 x d
  let quad := (((Value.rat 1474 1000).mul (f3.mul f2)).mul (at3 y c)).mul v
  let lin := (Value.rat 1 2).mul f3
  let term := if same then (Value.nat 0).sub ((gram x y).mul lin) else lin
  if c = d then quad.add term else quad

/-- Entries of the reduced local form H + 1000 UᵀU + WᵀW. -/
noncomputable def formEntry (p : Fin 3 → Value) (i j : ℕ) : Value :=
  let a := i/3
  let b := j/3
  let c := i%3
  let d := j%3
  let x := rows p a
  let y := rows p b
  let z := Value.nat 0
  let h := if a = b then (List.range 20).foldl (fun s k =>
    if k = a then s else s.add (singleBlock p a k c d true)) z else singleBlock p a b c d false
  let u := if a = b then ((Value.nat 1000).mul (at3 x c)).mul (at3 y d) else z
  let w := (if c = d then gram x y else z).sub ((at3 x d).mul (at3 y c))
  (h.add u).add w

noncomputable def exactInt (n : ℤ) : Value :=
  let m := Value.nat n.natAbs
  if n < 0 then (Value.nat 0).sub m else m

noncomputable def entryCheck (i j : ℕ) : Bool :=
  let z := CAP.PSD.dataEntry Local.params Local.rows i j
  let g := exactInt (if i = j then 2*z else z)
  let h := formEntry nominal i j
  let y := (Value.nat (2^30)).mul (if i = j then h.sub (Value.rat 105 10000) else h)
  (g.sub (Value.nat 2)).ltTest y && y.ltTest (g.add (Value.nat 2))

theorem localEntryChecks (i : Fin 60) : (List.range (60-i.val)).all (fun k => entryCheck i.val (i.val+k)) = true := by
  fin_cases i <;> decide +kernel

#print axioms localEntryChecks
end T20.Numeric
