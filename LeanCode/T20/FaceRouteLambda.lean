import T20.FaceRouteControls
import T20.FaceLambdaComplete
namespace T20.FaceRoute
open FaceQueue Routing FaceWordBinding Finset
noncomputable section
private theorem dropHead (v off len : Nat) : bytes v off (2+len) >>> 16=bytes v (off+2) len := by
  change readBits v (8*off) (8*(2+len)) >>> 16 = readBits v (8*(off+2)) (8*len)
  apply Nat.eq_of_testBit_eq;intro i
  rw [Nat.testBit_shiftRight,bit,bit]
  have cond : 16+i<8*(2+len) ↔ i<8*len := by omega
  simp only [cond,show 8*off+(16+i)=8*(off+2)+i by omega]
private theorem original_test (c : LocalCase) : FaceLambda.test c.book.book.block c.page.original c.i = true := by
  have bookIn : c.book.book∈batches := by rw [←FaceRate.same_ledgers];exact List.mem_map.mpr ⟨_,c.bookMem,rfl⟩
  have pageIn : c.page.original∈c.book.book.pages := by
    rw [← (FaceRate.all_shapes _ c.bookMem).1];exact List.mem_map.mpr ⟨_,c.pageMem,rfl⟩
  exact FaceLambda.all_lambdas c.book.book bookIn _ pageIn c.i
theorem original_nonnegative (c : LocalCase) : nonnegative (rawSeed c)=true := by
  have h := original_test c
  rw [nonnegative,seed_code,seed_degree]
  by_cases omitted : code c<4
  · simpa only [decide_eq_true omitted,Bool.true_or]
  · simp only [decide_eq_false omitted,Bool.false_or]
    rw [raw,dropHead,show (start c+1)+2=start c+3 by omega]
    change (decide (code c<4) || _) = true at h
    rw [decide_eq_false omitted,Bool.false_or] at h
    simpa only [nPayload,nCoeff,if_neg omitted,degree,start,originalDegree,originalOffset] using h
#print axioms original_nonnegative
end
end T20.FaceRoute
