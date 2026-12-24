import T20.CensusCutHist
namespace T20.PackedCensus.Abstract
open T20.Hull20 Finset
noncomputable section

def childHist (h d x y m : Nat) :=
  h + (unitOrZero (d+1-m) + unitOrZero (m+3) + unitOrZero (x+1) + unitOrZero (y+1)) -
    (unitOrZero d + unitOrZero x + unitOrZero y)

theorem histogram_detached {G : AdjTable} {f i a b : Vertex} {C : Vertex → Bool}
    (iv : i≠f) (sym : ∀ x y,G x y=G y x) (loop : ∀ k,G k k=false) (dead : ∀ k,G k f=false)
    (cut : ActiveCut G i a b C) :
    Census.histogram (N G f i a b C) = childHist (Census.histogram G) (Census.degree G i)
      (Census.degree G a) (Census.degree G b) (moved G i a b C).card := by
  let M := moved G i a b C
  let K := N G f i a b C
  let d := Census.degree G
  let e := Census.degree K
  have ab := cut.2.2.1
  have ia : i≠a := fun he => Bool.false_ne_true ((loop i).symm.trans (he ▸ cut.1))
  have ib : i≠b := fun he => Bool.false_ne_true ((loop i).symm.trans (he ▸ cut.2.1))
  have af : a≠f := fun he => Bool.false_ne_true ((dead i).symm.trans (he ▸ cut.1))
  have bf : b≠f := fun he => Bool.false_ne_true ((dead i).symm.trans (he ▸ cut.2.1))
  have oldf : d f=0 := by simp [d,Census.degree,hood,fun j => (sym f j).trans (dead j)]
  have oth (j) (ji : j≠i) (jf : j≠f) (ja : j≠a) (jb : j≠b) :
      unitOrZero (d j)=unitOrZero (e j) := congrArg unitOrZero (outside_degree sym iv ji jf ja jb (dead j)).symm
  have eq := sum_four iv ia ib af.symm bf.symm ab oth
  have ef : e f=M.card+3 := fresh_degree ab ia ib (loop i)
  have ei : e i=d i+1-M.card := center_degree iv (dead i)
  have ea : e a=d a+1 := end_degree (Or.inl rfl) ia.symm af (dead a)
  have eb : e b=d b+1 := end_degree (Or.inr rfl) ib.symm bf (dead b)
  rw [show (∑ j,unitOrZero (d j))=Census.histogram G from (hist_all G).symm,
      show (∑ j,unitOrZero (e j))=Census.histogram K from (hist_all K).symm,ei,ef,ea,eb,oldf] at eq
  rw [show unitOrZero 0=0 by decide,Nat.add_zero] at eq
  change Census.histogram K = childHist _ (d i) (d a) (d b) M.card
  unfold childHist
  omega

theorem switch_color {G : AdjTable} {i a b : Vertex} {C : Vertex → Bool}
    (cut : ActiveCut G i a b C) (col : Bool) : ActiveCut G i a b (fun z => C z == col) := by
  obtain ⟨ia,ib,ab,no,next,⟨k,hk,ka,kb,mk⟩,j,hj,ja,jb,mj⟩ := cut
  refine ⟨ia,ib,ab,no,fun x y xx yy xa xb ya yb e => congrArg (· == col) (next _ _ xx yy xa xb ya yb e),?_⟩
  cases col
  · exact ⟨⟨j,hj,ja,jb,by simp [mj]⟩,k,hk,ka,kb,by simp [mk]⟩
  · exact ⟨⟨k,hk,ka,kb,by simp [mk]⟩,j,hj,ja,jb,by simp [mj]⟩

theorem change_color (G : AdjTable) (f i a b : Vertex) (C : Vertex → Bool) (col : Bool) :
    N G f i a b (fun z => C z == col) = detached G f.val i a b C col := by
  funext x y; simp [N,detached,innerArc]
end
end T20.PackedCensus.Abstract
