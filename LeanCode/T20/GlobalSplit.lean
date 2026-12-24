import T20.GlobalContract
noncomputable section
open Finset
open scoped Classical
namespace T20.Hull20
abbrev Graph := AdjTable
abbrev edge (q : Graph) := q
def vertex (n : ℕ) : Vertex := ⟨n % 20,Nat.mod_lt _ (by decide)⟩
structure Link (G : AdjTable) (i : Vertex) (d : ℕ) (p : Equiv.Perm Vertex) : Prop where
  size : d < 20
  nbr : ∀ j, G i (p j) = true ↔ j.val < d
  step : ∀ j < d, G (p (vertex j)) (p (vertex ((j+1)%d))) = true

def ActiveCut (G : AdjTable) (i u v : Vertex) (C : Vertex → Bool) : Prop :=
  G i u = true ∧ G i v = true ∧ u ≠ v ∧ G u v = false ∧
    (∀ a b, G i a = true → G i b = true → a ≠ u → a ≠ v → b ≠ u → b ≠ v →
      G a b = true → C a = C b) ∧
    (∃ a, G i a = true ∧ a ≠ u ∧ a ≠ v ∧ C a = true) ∧
    (∃ b, G i b = true ∧ b ≠ u ∧ b ≠ v ∧ C b = false)

private theorem interval {f : ℕ → Bool} {s r : ℕ} (le : s ≤ r)
    (step : ∀ k, s ≤ k → k < r → f k = f (k+1)) : f s = f r := by
  induction r, le using Nat.le_induction with
  | base => rfl
  | succ r h ih => exact (ih (fun k a b => step k a (by omega))).trans (step r h (by omega))

def between (s r k : ℕ) := Nat.blt s k && Nat.blt k r

theorem two_arcs {f : ℕ → Bool} {s r d : ℕ} (sr : s < r) (rd : r < d)
    (step : ∀ k < d, k ≠ s → k ≠ r → (k+1)%d ≠ s → (k+1)%d ≠ r →
      f k = f ((k+1)%d)) (a b : ℕ) (ad : a < d) (bd : b < d)
    (as' : a ≠ s) (ar : a ≠ r) (bs : b ≠ s) (br : b ≠ r)
    (eq : between s r a = between s r b) : f a = f b := by
  have adv (k : ℕ) (l : k+1 < d) (a : k ≠ s) (b : k ≠ r)
      (c : k+1 ≠ s) (e : k+1 ≠ r) : f k = f (k+1) := by
    have z := step k (by omega) a b
    rw [Nat.mod_eq_of_lt l] at z
    exact z c e
  have mid (k) (h : s < k) (t : k < r) : f (s+1) = f k :=
    interval h (fun i hi ii => adv i (by omega) (by omega) (by omega) (by omega) (by omega))
  have left (k) (h : k < s) : f 0 = f k :=
    interval (Nat.zero_le _) (fun i _ ii => adv i (by omega) (by omega) (by omega) (by omega) (by omega))
  have right (k) (h : r < k) (t : k < d) : f k = f (d-1) :=
    interval (by omega) (fun i hi ii => adv i (by omega) (by omega) (by omega) (by omega) (by omega))
  have wrap (hs : 0 < s) (ht : r < d-1) : f (d-1) = f 0 := by
    have z := step (d-1) (by omega) (by omega) (by omega)
    rw [show d-1+1 = d by omega,Nat.mod_self] at z
    exact z (by omega) (by omega)
  have et : between s r a = true ↔ between s r b = true := by rw [eq]
  simp only [between,Bool.and_eq_true,Nat.blt_eq] at et
  rcases lt_or_gt_of_ne as' with h|h
  · rcases lt_or_gt_of_ne bs with k|k
    · exact (left _ h).symm.trans (left _ k)
    · exact (left _ h).symm.trans ((wrap (by omega) (by omega)).symm.trans (right _ (by omega) bd).symm)
  rcases lt_or_gt_of_ne ar with l|l
  · exact (mid _ h l).symm.trans (mid _ (by omega) (by omega))
  rcases lt_or_gt_of_ne bs with k|k
  · exact (right _ l ad).trans ((wrap (by omega) (by omega)).trans (left _ k))
  · exact (right _ l ad).trans (right _ (by omega) bd).symm

def off (G : AdjTable) (i u v x : Vertex) := G i x = true ∧ x ≠ u ∧ x ≠ v

theorem color_choice {E : Type} {p : E → Prop} (f g : E → Bool)
    (h : ∀ i j, p i → p j → f i = f j → g i = g j)
    (a : ∃ i, p i ∧ g i = true) (b : ∃ j, p j ∧ g j = false) :
    ∃ c : Bool, ∀ i, p i → f i = (g i == c) := by
  obtain ⟨i,pi,gi⟩ := a
  obtain ⟨j,pj,gj⟩ := b
  have ne : f i ≠ f j := fun e => (by decide : true ≠ false) (gi.symm.trans ((h i j pi pj e).trans gj))
  refine ⟨f i,fun x px => ?_⟩
  by_cases e : f x = f i
  · rw [h x i px pi e,gi,e]; cases f i <;> rfl
  have z : f x = f j := by
    cases a : f x <;> cases b : f i <;> cases c : f j <;> simp_all
  rw [h x j px pj z,gj]
  cases a : f x <;> cases b : f i <;> simp_all

variable {G : AdjTable} {i u v : Vertex} {d : ℕ} {p : Equiv.Perm Vertex} {C : Vertex → Bool}

theorem ActiveCut.swap (h : ActiveCut G i u v C) (sym : ∀ a b, G a b = G b a) :
    ActiveCut G i v u C := by
  obtain ⟨a,b,ne,no,step,⟨j,hj,ju,jv,cj⟩,⟨k,hk,ku,kv,ck⟩⟩ := h
  exact ⟨b,a,ne.symm,(sym _ _).trans no,
    fun x y hx hy xv xu yv yu e => step x y hx hy xu xv yu yv e,
    ⟨j,hj,jv,ju,cj⟩,⟨k,hk,kv,ku,ck⟩⟩

theorem choice_in_order (sym : ∀ a b, G a b = G b a) (link : Link G i d p) (cut : ActiveCut G i u v C)
    (lt : (p.symm u).val < (p.symm v).val) :
    let s := (p.symm u).val
    let r := (p.symm v).val
    s+2 ≤ r ∧ r < d ∧ ¬(s = 0 ∧ r+1 = d) ∧ ∃ c : Bool, ∀ a,
      off G i u v a → between s r (p.symm a).val = (C a == c) := by
  obtain ⟨x,y,ne,no,jump,⟨j,hj,ju,jv,cj⟩,⟨k,hk,ku,kv,ck⟩⟩ := cut
  let s := (p.symm u).val
  let r := (p.symm v).val
  let q (m) := p (vertex m)
  have index (m) (hm : m < d) : (p.symm (q m)).val = m := by
    simp [q, vertex, Nat.mod_eq_of_lt (hm.trans link.size)]
  have recov (a : Vertex) : q (p.symm a).val = a := by
    unfold q
    rw [show vertex (p.symm a).val = p.symm a by
      exact Fin.ext (Nat.mod_eq_of_lt (p.symm a).isLt), p.apply_symm_apply]
  have adj (a) : G i a = true ↔ (p.symm a).val < d := by
    simpa using link.nbr (p.symm a)
  have sr : s < r := lt
  have rd : r < d := (adj _).mp y
  have valid (m) (hm : m < d) (ms : m ≠ s) (mr : m ≠ r) : off G i u v (q m) :=
    ⟨(adj _).mpr ((index m hm).trans_lt hm),
      fun e => ms ((index m hm).symm.trans (congrArg (fun a => (p.symm a).val) e)),
      fun e => mr ((index m hm).symm.trans (congrArg (fun a => (p.symm a).val) e))⟩
  have step (m) (hm : m < d) (ms : m ≠ s) (mr : m ≠ r)
      (ms' : (m+1)%d ≠ s) (mr' : (m+1)%d ≠ r) :
      C (q m) = C (q ((m+1)%d)) :=
    have a := valid m hm ms mr
    have b := valid _ (Nat.mod_lt _ (by omega)) ms' mr'
    jump _ _ a.1 b.1 a.2.1 a.2.2 b.2.1 b.2.2 (link.step m hm)

  change s+2 ≤ r ∧ r < d ∧ ¬(s = 0 ∧ r+1 = d) ∧ ∃ c : Bool, ∀ a,
      off G i u v a → between s r (p.symm a).val = (C a == c)
  refine ⟨?_,rd,?_,color_choice _ _ ?_ ⟨j,⟨hj,ju,jv⟩,cj⟩ ⟨k,⟨hk,ku,kv⟩,ck⟩⟩
  · by_contra bad
    have e : s+1 = r := by omega
    have a : G (q s) (q ((s+1)%d)) = true := link.step s (by omega)
    rw [e, Nat.mod_eq_of_lt rd,show q s = u from recov _,show q r = v from recov _,no] at a
    contradiction
  · rintro ⟨hs,hr⟩
    have a : G (q r) (q ((r+1)%d)) = true := link.step r rd
    rw [hr,Nat.mod_self,← hs,show q s = u from recov _,show q r = v from recov _,sym,no] at a
    contradiction
  · intro a b ha hb e
    have inj {x y} (ne : x ≠ y) : (p.symm x).val ≠ (p.symm y).val :=
      fun t => ne (p.symm.injective (Fin.ext t))
    have tt := two_arcs (f := fun l => C (q l)) sr rd step _ _
      ((adj a).mp ha.1) ((adj b).mp hb.1)
      (inj ha.2.1) (inj ha.2.2) (inj hb.2.1) (inj hb.2.2) e
    simpa only [recov] using tt

def innerArc (G : AdjTable) (i u v : Vertex) (C : Vertex → Bool) (c : Bool) (a : Vertex) :=
  G i a && (a != u) && (a != v) && (C a == c)

def detached (G : AdjTable) (n : ℕ) (i u v : Vertex) (C : Vertex → Bool) (c : Bool)
    (a b : Vertex) : Bool :=
  let near := fun j => (j == i) || (j == u) || (j == v) || innerArc G i u v C c j
  let move := innerArc G i u v C c
  if a.val == n then near b
  else if b.val == n then near a
  else G a b && !(((a == i) && move b) || ((b == i) && move a))

def SplitOf (q : Graph) (n : ℕ) (H : AdjTable) : Prop :=
  ∃ (i u v : Vertex) (C : Vertex → Bool), i.val < n ∧ ActiveCut (T20.Hull20.edge q) i u v C ∧
    ∀ c, Same (detached (T20.Hull20.edge q) n i u v C c) H

theorem detached_swap (G : AdjTable) (n : ℕ) (i u v : Vertex) (C : Vertex → Bool) (c : Bool) :
    detached G n i u v C c = detached G n i v u C c := by
  funext a b
  have h (j) : innerArc G i u v C c j = innerArc G i v u C c j := by
    simp only [innerArc,Bool.and_comm,Bool.and_left_comm]
  simp only [detached,h,Bool.or_assoc,Bool.or_comm,Bool.or_left_comm]
def Prefix (n : ℕ) (q : Graph) : Prop :=
  ∀ i : Vertex, i.val < n → ∃ j, edge q i j = true

variable {G H : AdjTable} {q : Graph} {n : ℕ} {u v a b : Vertex}
theorem matches_support {p : Equiv.Perm Vertex} (hp : ∀ i j, edge q i j = G (p i) (p j))
    (i : Vertex) : i ∈ support (T20.Hull20.edge q) ↔ p i ∈ support G := by
  rw [mem_support,mem_support]
  exact ⟨fun ⟨j,hj⟩ => ⟨p j,(hp i j).symm.trans hj⟩,
    fun ⟨j,hj⟩ => ⟨p.symm j,by rw [hp,p.apply_symm_apply,hj]⟩⟩

theorem Prefix.positions (h : Prefix n q) (hn : n < 20)
    (size : (support G).card = n) {p : Equiv.Perm Vertex}
    (hp : ∀ i j, edge q i j = G (p i) (p j)) (i : Vertex) :
    p i ∈ support G ↔ i.val < n := by
  have hn' : (vertex n).val = n := Nat.mod_eq_of_lt hn
  have sub : Iio (vertex n) ⊆ support (T20.Hull20.edge q) :=
    fun j hj => mem_support.mpr (h j ((Fin.lt_def.mp (mem_Iio.mp hj)).trans_eq hn'))
  have sz : (support (T20.Hull20.edge q)).card = (support G).card := by
    refine card_bij (fun i _ => p i) (fun i t => (matches_support hp i).mp t)
      (fun _ _ _ _ t => p.injective t) ?_
    intro j hj
    exact ⟨p.symm j,(matches_support hp _).mpr (by simpa using hj),p.apply_symm_apply _⟩
  have t := eq_of_subset_of_card_le sub (by rw [sz,size,Fin.card_Iio,hn'])
  rw [← matches_support hp,←t,mem_Iio,Fin.lt_def,hn']

theorem away_swap (G : AdjTable) (sym : ∀ i j, G i j = G j i)
    {x y} (hx : x ∉ support G) (hy : y ∉ support G) (i j) :
    G (Equiv.swap x y i) (Equiv.swap x y j) = G i j := by
  have h (z k) : G (Equiv.swap x y z) k = G z k := by
    have a : G x k = false := Bool.eq_false_iff.mpr fun e => hx (mem_support.mpr ⟨k,e⟩)
    have b : G y k = false := Bool.eq_false_iff.mpr fun e => hy (mem_support.mpr ⟨k,e⟩)
    by_cases h₁ : z = x
    · rw [h₁,Equiv.swap_apply_left,a,b]
    by_cases h₂ : z = y
    · rw [h₂,Equiv.swap_apply_right,a,b]
    rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  rw [h,sym,h,sym]

theorem Prefix.rename (h : Prefix n q) (hn : n < 20) (e : Same (T20.Hull20.edge q) G)
    (size : (support G).card = n) (sym : ∀ i j, G i j = G j i)
    (hv : v ∉ support G) : ∃ p : Equiv.Perm Vertex,
    p (vertex n) = v ∧ ∀ i j, edge q i j = G (p i) (p j) := by
  obtain ⟨p,hp⟩ := e
  have t : p (vertex n) ∉ support G := by
    rw [h.positions hn size hp]
    exact not_lt.mpr (le_of_eq (Nat.mod_eq_of_lt hn).symm)
  exact ⟨p.trans (Equiv.swap (p (vertex n)) v),Equiv.swap_apply_left _ _,
    fun i j => (hp i j).trans (away_swap G sym t hv _ _).symm⟩
def pull (H : AdjTable) (p : Equiv.Perm Vertex) : AdjTable := fun i j => H (p i) (p j)

theorem pull_merge (H : AdjTable) (p : Equiv.Perm Vertex) (u v) :
    pull (merge H u v) p = merge (pull H p) (p.symm u) (p.symm v) := by
  funext i j
  simp [pull, merge,Equiv.eq_symm_apply,p.injective.eq_iff]

namespace Contractible
variable (h : Contractible H u v a b)
include h

theorem rename (p : Equiv.Perm Vertex) : Contractible (pull H p)
    (p.symm u) (p.symm v) (p.symm a) (p.symm b) := by
  refine ⟨fun _ _ => h.sym _ _,fun _ => h.loop _,?_,p.symm.injective.ne h.ab,
    ?_,?_,?_,?_,?_⟩
  · simp [pull,h.edge]
  · intro i;simpa [pull,Equiv.eq_symm_apply] using h.common (p i)
  · simp [pull,h.nonedge]
  · obtain ⟨i,hi,li,ri⟩ := h.left
    exact ⟨p.symm i,p.symm.injective.ne hi,by simp [pull,li],by simp [pull,ri]⟩
  · obtain ⟨j,hj,lj,rj⟩ := h.right
    exact ⟨p.symm j,p.symm.injective.ne hj,by simp [pull,lj],by simp [pull,rj]⟩
  · intro i j
    simpa [pull,Equiv.eq_symm_apply] using h.square (p i) (p j)

theorem exclusive {x} (hx : off (merge H u v) u a b x) :
    x ≠ u ∧ x ≠ v ∧ (H u x = true ∧ H v x = false ∨ H u x = false ∧ H v x = true) := by
  obtain ⟨xu,xv,t⟩ := h.merged_neighbor.mp hx.1
  have f : ¬(H u x = true ∧ H v x = true) := fun e =>
    ((h.common x).mp e).elim hx.2.1 hx.2.2
  exact ⟨xu,xv,t.elim (fun z => Or.inl ⟨z,Bool.eq_false_iff.mpr (fun b => f ⟨z,b⟩)⟩)
    (fun z => Or.inr ⟨Bool.eq_false_iff.mpr (fun a => f ⟨a,z⟩),z⟩)⟩

theorem active : ActiveCut (merge H u v) u a b (H v) := by
  refine ⟨h.mark_a,h.mark_b,h.ab,h.marked_nonedge,?_,?_,?_⟩
  · intro x y ex ey xa xb ya yb xy
    obtain ⟨xu,xv,tx⟩ := h.exclusive ⟨ex,xa,xb⟩
    obtain ⟨yu,yv,ty⟩ := h.exclusive ⟨ey,ya,yb⟩
    by_cases e : x = y
    · rw [e]
    have he : H x y = true := by simpa [merge,xv,yv,e,xu,yu] using xy
    rcases tx with ⟨l,r⟩|⟨l,r⟩ <;> rcases ty with ⟨s,t⟩|⟨s,t⟩
    · rw [r,t]
    · have := h.square x y xv yu l r s t
      simp [he] at this
    · have := h.square y x yv xu s t l r
      rw [h.sym,he] at this; contradiction
    · rw [r,t]
  · obtain ⟨j,hj,lj,rj⟩ := h.right
    have ne : j ≠ v := fun e => by rw [e,h.loop] at rj;contradiction
    have no : ¬(j = a ∨ j = b) := fun e => by
      have t := ((h.common j).mpr e).1
      rw [lj] at t;contradiction
    exact ⟨j,h.merged_neighbor.mpr ⟨hj,ne,Or.inr rj⟩,fun e => no (Or.inl e),
      fun e => no (Or.inr e),rj⟩
  · obtain ⟨j,hj,lj,rj⟩ := h.left
    have ne : j ≠ u := fun e => by rw [e,h.loop] at lj;contradiction
    have no : ¬(j = a ∨ j = b) := fun e => by
      have t := ((h.common j).mpr e).2
      rw [rj] at t;contradiction
    exact ⟨j,h.merged_neighbor.mpr ⟨ne,hj,Or.inl lj⟩,fun e => no (Or.inl e),
      fun e => no (Or.inr e),rj⟩

end Contractible
def exchange (u v : Vertex) (c : Bool) : Equiv.Perm Vertex :=
  if c then Equiv.refl _ else Equiv.swap u v

namespace Contractible
variable (h : Contractible H u v a b)
include h

theorem flag (x : Vertex) : ((x == a) || (x == b)) = (H u x && H v x) := by
  apply Bool.eq_iff_iff.mpr
  simp [h.common]

theorem inner (x : Vertex) (c : Bool) :
    innerArc (merge H u v) u a b (H v) c x =
    (merge H u v u x && !(H u x && H v x) && (H v x == c)) := by
  rw [← h.flag]
  unfold innerArc
  cases p : (x == a) <;> cases q : (x == b) <;>
    simp only [bne_eq,p,q,Bool.not_true,Bool.not_false,Bool.false_or,Bool.true_or,
      Bool.and_false,Bool.and_true]

theorem outside {x} (xu : x ≠ u) (xv : x ≠ v) :
    merge H u v u x = (H u x || H v x) ∧ ∀ c, exchange u v c x = x := by
  refine ⟨by simp [merge,h.distinct,xv,xu.symm],?_⟩
  intro c; cases c <;> simp [exchange,Equiv.swap_apply_of_ne_of_ne xu xv]

theorem near (x : Vertex) (c : Bool) :
    ((x == u) || (x == a) || (x == b) || innerArc (merge H u v) u a b (H v) c x) =
    H (exchange u v c v) (exchange u v c x) := by
  rw [Bool.or_assoc (x == u) (x == a),h.flag,h.inner]
  by_cases xu : x = u
  · subst x
    cases c <;> simp [exchange,h.edge,(h.sym v u).trans h.edge]
  by_cases xv : x = v
  · subst x
    cases c <;> simp [exchange,h.distinct.symm,h.loop,merge]
  obtain ⟨e,f⟩ := h.outside xu xv
  rw [e,f]
  cases c <;> cases p : H u x <;> cases q : H v x <;> simp [exchange,xu,p,q]

theorem stays (x : Vertex) (xv : x ≠ v) (c : Bool) :
    (merge H u v u x && !innerArc (merge H u v) u a b (H v) c x) =
    H (exchange u v c u) (exchange u v c x) := by
  by_cases xu : x = u
  · subst x
    simp [merge,h.loop]
  obtain ⟨e,f⟩ := h.outside xu xv
  rw [h.inner,e,f]
  cases c <;> cases p : H u x <;> cases q : H v x <;> simp [exchange,p,q]

theorem expand (hv : v.val = n) (c : Bool) :
    Same (detached (merge H u v) n u a b (H v) c) H := by
  refine ⟨exchange u v c,fun i j => ?_⟩
  unfold detached
  dsimp only
  have eq (z : Vertex) : (z.val == n) = true ↔ z = v := by
    rw [beq_iff_eq,← hv]; exact Fin.val_inj
  by_cases iv : i = v
  · rw [if_pos ((eq i).mpr iv),iv]
    exact h.near _ _
  rw [if_neg (mt (eq i).mp iv)]
  by_cases jv : j = v
  · rw [if_pos ((eq j).mpr jv),jv,h.sym]
    exact h.near _ _
  rw [if_neg (mt (eq j).mp jv)]
  by_cases iu : i = u
  · subst i
    by_cases ju : j = u
    · subst j; simp [merge,h.loop]
    simpa [show (j == u) = false by simp [ju]] using h.stays j jv c
  by_cases ju : j = u
  · subst j
    rw [h.merged_sym,h.sym]
    simpa [show (i == u) = false by simp [iu]] using h.stays i iv c
  rw [(h.outside iu iv).2,(h.outside ju jv).2]
  by_cases ij : i = j
  · subst j; simp [merge,h.loop]
  simp [merge,iv,jv,iu,ju,ij]

theorem inverse_split (hn : n < 20) (size : (support (merge H u v)).card = n)
    (e : Same (T20.Hull20.edge q) (merge H u v)) (hq : Prefix n q) : SplitOf q n H := by
  obtain ⟨p,fresh,ep⟩ := hq.rename hn e size h.merged_sym merged_deleted
  have c := h.rename p
  have t : T20.Hull20.edge q = merge (pull H p) (p.symm u) (p.symm v) := by
    rw [← pull_merge]
    exact funext fun i => funext fun j => ep i j
  have hv : (p.symm v).val = n :=
    have heq : p.symm v = vertex n := by rw [← fresh,p.symm_apply_apply]
    by rw [heq]; exact Nat.mod_eq_of_lt hn
  have hl : (p.symm u).val < n := by
    rw [← hq.positions hn size ep, p.apply_symm_apply]
    exact mem_support.mpr ⟨a,h.mark_a⟩
  refine ⟨p.symm u,p.symm a,p.symm b,(pull H p) (p.symm v),hl,?_,fun k => ?_⟩
  · rw [t]; exact c.active
  · rw [t]
    obtain ⟨r,hr⟩ := c.expand hv k
    exact ⟨r.trans p,hr⟩

end Contractible

theorem census_of_stack (rows : ℕ → List AdjTable) (keep : ℕ → AdjTable → Prop)
    (base : octahedral ∈ rows 6) (prefixOk : ∀ n q, q ∈ rows n → Prefix n q)
    (backward : ∀ {n H u v a b}, Contractible H u v a b → keep (n+1) H → keep n (merge H u v))
    (forward : ∀ n q H, n < 20 → q ∈ rows n → SplitOf q n H → keep (n+1) H → ∃ R ∈ rows (n+1), Same R H)
    {n : ℕ} {H : AdjTable} (h : Stack n H) (hn : n ≤ 20) (hk : keep n H) : ∃ R ∈ rows n, Same R H := by
  induction h with
  | oct e => exact ⟨_,base,e⟩
  | @contract n H u v a b h size prev ih =>
    obtain ⟨q,member,iso⟩ := ih (by omega) (backward h hk)
    exact forward n q H (by omega) member (h.inverse_split (by omega) size iso (prefixOk n q member)) hk

#print axioms Contractible.inverse_split
#print axioms census_of_stack
end T20.Hull20
