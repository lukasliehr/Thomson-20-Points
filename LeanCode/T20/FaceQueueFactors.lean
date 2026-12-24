import T20.FaceQueueJoin
namespace T20.FaceQueue
open Routing
noncomputable section
def signed64 (v : Nat) := if v<2^63 then (v:Int) else (v:Int)-2^64
def sig (w digit : Nat) : Int := (digit:Int)-(2:Int)^(w-1)
def squares (w centre mask : Nat) : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,u => let digit := u &&& mask
             let a := digit-centre+(centre-digit)
             a*a+squares w centre mask n (u >>> w)
def angle (w scale mask : Nat) : Nat → Nat → Int
  | 0,_ => 0
  | n+1,u => let m := sig w (u &&& mask)*(scale:Int)
             (m*(if 0≤m then 6746518853 else 6746518852)+1048575)/1048576+angle w scale mask n (u >>> w)
def factorCheck (block : Routing.Block) (p : Page) (i : Nat) : Bool :=
  let a := bytes p.address (126*i+4) 4-block.faceStart
  let cd := bytes block.faceData (a+1) 1
  let d := bytes block.faceData (a+2) 1
  let w := d+2
  let raw := bytes block.faceData (a+3) ((520*w+7)/8)
  CAP.frcN raw fun u =>
  let mask := (1 <<< w)-1
  let sq := squares w (1 <<< (w-1)) mask 500 u
  let trace := -((sq <<< (2*(21-d))):Int)/64
  let piCost := -angle w (1 <<< (26-d)) mask 20 (u >>> (500*w))
  cd < 8 && 8≤d && d≤21 && bytes block.faceData a 1 == 0 &&
    trace == signed64 (bytes p.book (1824*i) 8) && piCost == signed64 (bytes p.book (1824*i+8) 8)

def Factors (b : Batch) := ∀ p ∈ b.pages, ∀ i : Fin p.size, factorCheck b.block p i = true
def AllFactors (xs : List Batch) := ∀ b ∈ xs, Factors b
theorem fpNil (b : Routing.Block) : ∀ p ∈ ([] : List Page), ∀ i : Fin p.size, factorCheck b p i = true := by simp
theorem fpCons (b : Routing.Block) (p : Page) (ps : List Page) (hp : ∀ i : Fin p.size, factorCheck b p i = true)
    (hs : ∀ p ∈ ps, ∀ i : Fin p.size, factorCheck b p i = true) :
    ∀ q ∈ p::ps, ∀ i : Fin q.size, factorCheck b q i = true := by
  intro q h
  rcases List.mem_cons.mp h with rfl | h
  · exact hp
  · exact hs _ h
theorem fbNil : AllFactors [] := by simp [AllFactors]
theorem fbCons {b l} (hb : Factors b) (hl : AllFactors l) : AllFactors (b::l) := by
  intro x h
  rcases List.mem_cons.mp h with rfl | h
  · exact hb
  · exact hl _ h
theorem fbAppend {a b} (ha : AllFactors a) (hb : AllFactors b) : AllFactors (a++b) := by
  intro x h
  exact (List.mem_append.mp h).elim (ha _) (hb _)
end
end T20.FaceQueue
