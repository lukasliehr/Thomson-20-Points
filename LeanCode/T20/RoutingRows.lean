import T20.RoutingTerminals
namespace T20.Routing
structure Addressed where
  block : Block
  pairOffsets : Nat
  faceOffsets : Nat

def pos (ns i : Nat) := bytes ns (4*i) 4

def Assigned (a : Addressed) (i : Nat) : Prop :=
  let b := a.block
  let key := bytes b.keys (24*i) 24
  let route := bytes b.routes i 1
  let p := pos a.pairOffsets i
  let q := pos a.pairOffsets (i+1)
  let f := pos a.faceOffsets i
  let g := pos a.faceOffsets (i+1)
  let h := bytes b.pairData p 1
  let t := terminals.findIdx? (fun e => e.key == key)
  key = graphKey (bytes b.masks (80*i) 80) ∧ p < q ∧ q ≤ b.pairSize ∧ f ≤ g ∧ g ≤ b.faceSize ∧
    (i=0 → p=0 ∧ f=0) ∧ (i+1=b.size → q=b.pairSize ∧ g=b.faceSize) ∧
    (if route=0 then h ≠ 0 ∧ 2 ≤ h/16 ∧ h/16 ≤ 6 ∧ 8 ≤ h%16 ∧ t=none ∧ f=g ∧ q=p+1+(500*(h%16+1)+7)/8
     else if route=1 then h=0 ∧ q=p+1 ∧ t=none ∧ f+4<g ∧ g=f+4+bytes b.faceData f 4
     else h=0 ∧ q=p+1 ∧ f=g ∧ t=some (route-2) ∧
       (terminals[route-2]?).map (fun e => (e.index,e.key)) = some (b.first+i,key))

instance (a : Addressed) (i : Nat) : Decidable (Assigned a i) := by unfold Assigned; infer_instance

def testRows (a : Addressed) : Bool := (List.range a.block.size).all fun i => decide (Assigned a i)
def Covers (xs : List Addressed) : Prop := ∀ a ∈ xs, ∀ i < a.block.size, Assigned a i

theorem prependRows {a xs} (ha : testRows a = true) (hs : Covers xs) : Covers (a::xs) := by
  intro b hb i hi
  rcases List.mem_cons.mp hb with rfl | hm
  · exact of_decide_eq_true (List.all_eq_true.mp ha i (List.mem_range.mpr hi))
  · exact hs b hm i hi

theorem emptyRows : Covers [] := by simp [Covers]
theorem appendRows {xs ys} (hx : Covers xs) (hy : Covers ys) : Covers (xs++ys) := by
  intro a ha
  exact (List.mem_append.mp ha).elim (hx a) (hy a)
end T20.Routing
