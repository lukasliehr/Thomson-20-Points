import Mathlib.Data.Rat.Defs
namespace T20.GeometryStrongCrossing
def row (j : Fin 7) : Nat × Nat × Nat :=
  if j=0 then (4250,4901,3946) else if j=1 then (4300,5052,4028) else if j=2 then (4350,5339,4108) else if j=3 then (4400,5696,4186) else if j=4 then (4420,5888,4216) else if j=5 then (4430,6014,4231) else (4440,6214,4246)
def b : ℚ := 778/1000
def B : ℚ := 765/1000
def P : ℚ := (1+425/1000)/2
def p (j : Fin 7) : ℚ := (1+((row j).1 : ℚ)/10000)/2
def lo (i : Fin 2500) : ℚ := (i.val:ℚ)/10000
def hi (i : Fin 2500) : ℚ := ((i.val:ℚ)+1)/10000
def e (i : Fin 2500) : ℚ := B+(b-B)*hi i
def r (j : Fin 7) (i : Fin 2500) := p j+(1-p j)*(lo i)^2
def c (j : Fin 7) (i : Fin 2500) := (e i-r j i)/(1-e i)
def side (j : Fin 7) (i : Fin 2500) : ℚ :=
  let ρ := (1-c j i)/2
  max (b-(b-p j+(1-p j)*hi i)/ρ) (2*B-b-2*(B-p j)/ρ)
def crossFloor (j : Fin 7) (i : Fin 2500) := 2*(r j i-(c j i)^2)/(1-(c j i)^2)-1
abbrev Conclusions (j : Fin 7) (i : Fin 2500) : Prop :=
  c j i < 1 ∧ ((row j).2.1 : ℚ)/10000 < side j i ∧ ((row j).2.2 : ℚ)/10000 < crossFloor j i
abbrev Cell (j : Fin 7) (i : Fin 2500) : Prop :=
  e i < 1 ∧ (c j i < 0 ∨ B+(b-B)*c j i < p j+(1-p j)*lo i ∨ P+(1-P)*(c j i)^2 < r j i ∨ Conclusions j i)
def cellIndex (b k : Fin 50) : Fin 2500 := ⟨50*b.val+k.val, by have := b.isLt; have := k.isLt; omega⟩
end T20.GeometryStrongCrossing
