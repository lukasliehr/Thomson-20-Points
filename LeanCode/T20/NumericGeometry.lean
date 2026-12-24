import T20.NumericSeed

namespace T20.Numeric

abbrev V3 := Value × Value × Value

noncomputable def rot (j : ℕ) (x y z : Value) : V3 :=
  let c := if j = 0 then Value.nat 1 else (Value.nat 0).sub (Value.rat 1 2)
  let s := if j = 0 then Value.nat 0 else
    let t := ((Value.nat 3).sqrt).mul (Value.rat 1 2)
    if j = 1 then t else (Value.nat 0).sub t
  (((c.mul x).sub (s.mul y)), (s.mul x).add (c.mul y), z)

noncomputable def rows (p : Fin 3 → Value) : ℕ → V3 :=
  let a := p 0
  let b := p 1
  let c := p 2
  let z := Value.nat 0
  let o := Value.nat 1
  let r := fun t : Value => (o.sub (t.mul t)).sqrt
  let up := fun j t => rot j ((r t).mul (Value.rat 1 2))
    (((Value.nat 3).sqrt).mul ((r t).mul (Value.rat 1 2))) t
  let lo := fun j t => rot j (r t) z t
  let eq := fun j (e : Value) => rot j c (e.mul (r c)) z
  let v := z.sub o
  fun i => match i with
    | 0 => lo 0 (z.sub b) | 1 => eq 2 v | 2 => up 0 a | 3 => lo 2 b
    | 4 => (z,z,o) | 5 => up 2 (z.sub a) | 6 => eq 0 v | 7 => up 2 a
    | 8 => lo 2 (z.sub b) | 9 => lo 0 b | 10 => up 1 a | 11 => lo 1 b
    | 12 => eq 2 o | 13 => (z,z,v) | 14 => up 1 (z.sub a) | 15 => eq 0 o
    | 16 => eq 1 o | 17 => eq 1 v | 18 => lo 1 (z.sub b) | _ => up 0 (z.sub a)

noncomputable def gram (x y : V3) : Value :=
  ((x.1.mul y.1).add (x.2.1.mul y.2.1)).add (x.2.2.mul y.2.2)

noncomputable def charge (p : Fin 3 → Value) (i j : ℕ) : Value :=
  let t := gram (rows p i) (rows p j)
  ((Value.nat 2).sub ((Value.nat 2).mul t)).sqrt.inv

noncomputable def rowEnergy (p : Fin 3 → Value) (i : ℕ) : Value :=
  (List.range (19 - i)).foldl (fun a k => a.add (charge p i (i + k + 1))) (Value.nat 0)

noncomputable def totalEnergy (p : Fin 3 → Value) : Value :=
  (List.range 19).foldl (fun a i => a.add (rowEnergy p i)) (Value.nat 0)

noncomputable def eFloor : Value :=
  Value.rat 1508815683337565033884013977201939530942796706073823694265339459040518099651010769682492552224304702352 (10^100)

noncomputable def eCeil : Value := eFloor.add (Value.rat 1 (10^100))

noncomputable def nominal : Fin 3 → Value := fun i => narrow i 0 ⟨le_rfl, zero_le_one⟩

set_option maxRecDepth 16000 in
theorem pairProbe : (Value.nat 0).ltTest (charge nominal 0 1) = true := by decide +kernel

end T20.Numeric
