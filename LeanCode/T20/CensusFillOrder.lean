import T20.CensusPartialOrder
namespace T20.PackedCensus.PartialOrder
open T20.Hull20 T20.CensusAssociation CAP CAP.Enum
noncomputable section
set_option maxHeartbeats 60000
set_option maxRecDepth 650
def encoding (p : Equiv.Perm Vertex) := CAP.packSum 5 20 (fun k => (p (vertex k)).val)
def filled (D : RingData) (p : Equiv.Perm Vertex) : RingData :=
  {D with forward := encoding p,inverse := encoding p.symm}

theorem readEncoding (p : Equiv.Perm Vertex) (k : Nat) (h : k<20) : dig (encoding p) k=(p (vertex k)).val := by
  have eq : dig (encoding p) k=CAP.slot 5 (encoding p) k := Nat.and_comm _ _
  rw [eq,encoding,CAP.slot_packSum _ _ _ (fun i _ => (p (vertex i)).isLt.trans (by decide)) k h]

theorem left_from {c : Census.Code} (h : ∀ j : Vertex, dig c.fwd j.val<20 ∧ dig c.rev (dig c.fwd j.val)=j.val) :
    leftCode c=true := by
  unfold leftCode
  apply (allBelow_iff _ _).mpr
  intro j hj
  simpa only [force_apply,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq] using h ⟨j,hj⟩

theorem encode_at (p : Equiv.Perm Vertex) (j : Vertex) : dig (encoding p) j.val=(p j).val :=
  (readEncoding p j.val j.isLt).trans (congrArg (fun a : Vertex => (p a).val) (Fin.ext (Nat.mod_eq_of_lt j.isLt)))

theorem fullLeft (p : Equiv.Perm Vertex) : leftCode ⟨encoding p,encoding p.symm⟩=true := by
  apply left_from
  intro j
  change dig (encoding p) j.val<20 ∧ dig (encoding p.symm) (dig (encoding p) j.val)=j.val
  rw [encode_at p j,encode_at p.symm (p j),p.symm_apply_apply]
  exact ⟨(p j).isLt,rfl⟩

structure Front (D E : RingData) : Prop where
  deg : E.degree=D.degree
  pre : E.prefixes=D.prefixes
  rep : E.replies=D.replies
  pos : ∀ j<D.degree, dig E.forward j=dig D.forward j

theorem Front.pref {D E} (h : Front D E) (old : prefixSteps D.ring D.prefixes=true) : prefixSteps E.ring E.prefixes=true := by
  obtain ⟨z,pre⟩ := Bool.and_eq_true_iff.mp old
  unfold prefixSteps
  change (Nat.beq (CAP.slot 20 E.prefixes 0) 0 && allBelow _ E.degree) = true
  rw [h.pre,h.deg,Bool.and_eq_true]
  refine ⟨z,(allBelow_iff _ _).mpr (fun j hj => ?_)⟩
  have a := (allBelow_iff _ _).mp pre j hj
  have eq : digit E.forward j=digit D.forward j := (Nat.and_comm _ _).trans ((h.pos j hj).trans (Nat.and_comm _ _))
  change Nat.beq _ (CAP.slot 20 D.prefixes j ||| (1 <<< digit E.forward j))=true
  rw [eq];exact a

theorem transfer_basic {D E : RingData} {g n : Nat} {i : Vertex} (h : Front D E) (left : leftCode E.ring.order=true)
    (ok : shortBasic g n i.val (degrees g 20) D=true) : ringBasic g n i.val E=true := by
  simp only [shortBasic,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq,Nat.beq_eq] at ok
  obtain ⟨⟨⟨⟨⟨lo,up⟩,_⟩,pr⟩,last⟩,step⟩ := ok
  simp only [ringBasic,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq,Nat.beq_eq]
  refine ⟨⟨⟨⟨⟨left,by rw [h.deg];exact lo⟩,by rw [h.deg];exact up⟩,h.pref pr⟩,?_⟩,?_⟩
  · rw [h.deg,h.pre];exact last
  · rw [h.deg]
    apply (allBelow_iff _ _).mpr
    intro j hj
    rw [h.pos j hj,h.pos _ (Nat.mod_lt _ (by omega))]
    exact (allBelow_iff _ _).mp step j hj

theorem short_parts {g n i old : Nat} {D : RingData} (ok : shortBasic g n i old D=true) :
    D.degree<n ∧ CAP.slot 5 old i=D.degree ∧ prefixSteps D.ring D.prefixes=true ∧ rawRow g i=CAP.slot 20 D.prefixes D.degree := by
  simp only [shortBasic,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq] at ok
  exact ⟨ok.1.1.1.1.2,ok.1.1.1.2,ok.1.1.2,ok.1.2⟩

attribute [local irreducible] encoding leftCode dig prefixSteps prefixesValid
theorem use_words (D : RingData) (fw rev : Nat) (fd : ∀ j<D.degree,dig fw j=dig D.forward j)
    (left : leftCode ⟨fw,rev⟩=true) : ∃ E : RingData, Front D E ∧ leftCode E.ring.order=true := by
  let E : RingData := ⟨D.degree,fw,rev,D.prefixes,D.replies⟩
  have f (j : Nat) (hj : j<D.degree) : dig E.forward j=dig D.forward j := fd j hj
  exact ⟨E,⟨rfl,rfl,rfl,f⟩,left⟩

theorem certified_front {g : Nat} {i : Vertex} {D : RingData} (lt : D.degree<20) (count : Census.degree (laneGraph 24 g) i=D.degree)
    (pr : prefixesValid D.ring D.prefixes=true) (last : rawRow g i.val=CAP.slot 20 D.prefixes D.degree) :
    ∃ E : RingData, Front D E ∧ leftCode E.ring.order=true := by
  obtain ⟨p,same⟩ := prefix_extension (g:=g) (i:=i) (D:=D) lt count pr last
  exact use_words D (encoding p) (encoding p.symm) (fun j hj => (readEncoding p j (hj.trans lt)).trans (same j hj)) (fullLeft p)

attribute [local irreducible] CAP.slot degrees Census.degree shortBasic ringBasic

theorem complete_order {g n : Nat} {i : Vertex} {D : RingData} (hn : n<20)
    (ok : shortBasic g n i.val (degrees g 20) D=true) :
    ∃ E : RingData, Front D E ∧ ringBasic g n i.val E=true := by
  have data := short_parts (g:=g) (n:=n) (i:=i.val) (old:=degrees g 20) (D:=D) ok
  have cnt := (degreeAt g i).symm.trans data.2.1
  have px := steps_prefix (R:=D.ring) (pref:=D.prefixes) data.2.2.1
  obtain ⟨E,front,left⟩ := certified_front (g:=g) (i:=i) (D:=D) (data.1.trans hn) cnt px data.2.2.2
  exact ⟨E,front,transfer_basic (D:=D) (E:=E) (g:=g) (n:=n) (i:=i) front left ok⟩

def rest (count i old pat jobs total : Nat) (D : RingData) :=
  frcN (Incidence.basis old D D.degree) fun B => frcN (Incidence.posWord D) fun pos =>
    allBelow (fun s => Incidence.test old B pos pat D s &&
      frcN (CAP.slot 20 pos s) fun mask => Nat.beq mask 0 ||
        allBelow (fun r => !(mask.testBit r) || Incidence.matchOne count i jobs total D s r) D.degree) D.degree
def shortRing (count n g i old pat jobs total : Nat) (D : RingData) :=
  shortBasic g n i old D && rest count i old pat jobs total D

theorem basis_front {D E : RingData} (h : Front D E) (old k : Nat) (hk : k≤D.degree) :
    Incidence.basis old E k=Incidence.basis old D k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change Incidence.basis old E k ||| (1 <<< (20*CAP.slot 5 old (dig E.forward k)+k)) =
      Incidence.basis old D k ||| (1 <<< (20*CAP.slot 5 old (dig D.forward k)+k))
    rw [ih (by omega),h.pos k (by omega)]

theorem full_rest {D E : RingData} (h : Front D E) (count i old pat jobs total : Nat)
    (ok : rest count i old pat jobs total D=true) : rest count i old pat jobs total E=true := by
  have pos : Incidence.posWord E=Incidence.posWord D := by simp only [Incidence.posWord,h.rep,h.deg]
  unfold rest at ok ⊢
  simp only [force_apply] at ok ⊢
  rw [h.deg,pos,basis_front h old _ (Nat.le_refl _)]
  apply (allBelow_iff _ _).mpr
  intro s hs
  obtain ⟨test,positive⟩ := Bool.and_eq_true_iff.mp ((allBelow_iff _ _).mp ok s hs)
  refine Bool.and_eq_true_iff.mpr ⟨?_,?_⟩
  · unfold Incidence.test Incidence.boundary
    rw [h.pos s hs,h.deg]
    exact test
  · simpa only [Incidence.matchOne,h.rep,h.pre,h.deg] using positive

theorem short_sound {count n g pat jobs total : Nat} {i : Vertex} {D : RingData} (hn : n<20)
    (ok : shortRing count n g i.val (degrees g 20) pat jobs total D=true) :
    ∃ E : RingData, Incidence.checkedRing count n g i.val (degrees g 20) pat jobs total E=true := by
  unfold shortRing at ok
  obtain ⟨first,other⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨E,h,basic⟩ := complete_order (g:=g) (n:=n) (i:=i) (D:=D) hn first
  exact ⟨E,Bool.and_eq_true_iff.mpr ⟨basic,full_rest h count i.val (degrees g 20) pat jobs total other⟩⟩
end
end T20.PackedCensus.PartialOrder
