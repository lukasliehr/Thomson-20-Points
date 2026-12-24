import T20.FaceWideRange
namespace T20.FaceWide.Kernel
open FaceTile Algebra Finset
noncomputable section
abbrev Table := Fin 19 → ℤ
def Matches (p : Payload) (table : Table) := ∀ v, table v=join (fun c => centered (p c v))
def values {α} (F : Face) (table : Table) (k : ℤ → α) :=
  freeze (fun a => FaceEnum.sumF (fun q => F.line a q false * centered (stripes a q))) fun lo =>
  freeze (fun a => FaceEnum.sumF (fun q => F.line a q true * centered (stripes a q))) fun hi =>
  Pair.forceInt (F.threshold*unit) fun floor =>
    k (16384*join (fun c => (if c.val.testBit 0 then hi 0 else lo 0) + (if c.val.testBit 1 then hi 1 else lo 1) +
      (if c.val.testBit 2 then hi 2 else lo 2)-floor) +
      FaceEnum.sumF (fun a => FaceGuarded.product (F.mu a) (if 0<F.mu a then table ⟨a.val,by omega⟩ else table ⟨3+a.val,by omega⟩)) +
      FaceEnum.sumF (fun j => FaceGuarded.product (F.lam j) (table ⟨6+j.val,by omega⟩)))
theorem values_eq {α} (F : Face) (u : Payload) (t : Table) (h : Matches u t) (k : ℤ → α) :
    values F t k = k (join (base F (decode u stripes))) := by
  have same (j : Fin 19) := h j
  have chooser (P : Prop) [Decidable P] (A B : Corner → ℤ) : (if P then join A else join B)=join (fun c => if P then A c else B c) := by
    by_cases hp : P <;> simp only [hp,if_true,if_false]
  rw [←FaceEnum.values_eq F (decode u stripes) (fun b => k (join b))]
  simp only [values,FaceEnum.values,freeze_eq,Pair.forceInt_eq,FaceGuarded.product_eq,chooser,
    FaceEnum.sumF_spec,join_add,join_scale,join_sum,same,decode]
def bigUnit : ℤ := (repeated unit.toNat : Nat)
theorem bigUnit_eq : bigUnit=join (fun _ => unit) := by
  rw [bigUnit,repeat_pack]
  exact (pack_join (fun _ : Corner => unit) (fun _ => Int.natCast_nonneg _)).symm
def check (F : Face) (t : Table) (gs : List Group) :=
  FaceEnum.small F && CAP.Enum.allList validGroup gs && values F t (fun z =>
    CAP.Enum.allList (fun g => g.mask<2^(step-88) &&
      checkWord (2^88*bigUnit+(g.den:ℤ)*z-FaceGuarded.product g.num (t 18)) (repeated g.mask)) gs)
theorem accepted {F : Face} {t : Table} {gs : List Group} {u : Payload} (matching : Matches u t)
    {r : Row} (src : Source (decode u stripes) r) (bounds : DataBounds r) (h : check F t gs=true) :
    FaceEnum.packedRun F (decode u stripes) gs=true := by
  rw [check,values_eq F u t matching] at h
  obtain ⟨⟨small,groups⟩,wide⟩ := Bool.and_eq_true_iff.mp h |>.elim (fun a b => And.intro (Bool.and_eq_true_iff.mp a) b)
  rw [FaceEnum.packedRun,FaceEnum.values_eq]
  apply Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨small,groups⟩,?_⟩
  apply (FaceEnum.all_spec _).mpr;intro c;rw [Pair.forceInt_eq]
  apply (CAP.Enum.allList_iff _ _).mpr;intro g member
  have both := Bool.and_eq_true_iff.mp ((CAP.Enum.allList_iff _ _).mp wide g member)
  have weighted : join (fun v => groupWord g (base F (decode u stripes) v) ((decode u stripes).support v)) =
      2^88*bigUnit+(g.den:ℤ)*join (base F (decode u stripes))-FaceGuarded.product g.num (t 18) := by
    have source18 := matching 18
    simp only [groupWord,join_sub,join_add,join_scale,bigUnit_eq,FaceGuarded.product_eq,source18,decode]
  apply checkpoint _ (group_range g F _ r src bounds (FaceEnum.small_eq _ ▸ small) ((CAP.Enum.allList_iff _ _).mp groups g member)) _ (of_decide_eq_true both.1) _ c
  rw [weighted];exact both.2
#print axioms accepted
end
end T20.FaceWide.Kernel
