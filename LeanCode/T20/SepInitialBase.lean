import CAP.UniPos.PolySound
noncomputable section
namespace T20.SepInitialBase
open CAP.UniPos
set_option maxHeartbeats 0
set_option maxRecDepth 10000
def H (x : ℝ) : ℝ := (7240667080176043/10240000000000000)*x^0 + (1810803054390057/5120000000000000)*x^1 + (273363942834171/1024000000000000)*x^2 + (214662521702423/1024000000000000)*x^3 + (100252414966697/2048000000000000)*x^4 + (-324487311930369/5120000000000000)*x^5 + (1793900670274713/2560000000000000)*x^6 + (330356767335309/204800000000000)*x^7 + (-117141420126159/2048000000000000)*x^8 + (-480723717628297/204800000000000)*x^9 + (-716185527890261/1024000000000000)*x^10 + (1586614048385457/1024000000000000)*x^11 + (4714916075228723/10240000000000000)*x^12 + (-109656320909247/204800000000000)*x^13 + (151430157446103/1024000000000000)*x^15
def params : PParams := ⟨31,64,63,316,7,0,0⟩
def data : ℕ := 0x405613fcf6db666040000000000000003d7a6a16c492803040000000000000004885a251f4f6722040000000000000002eb94230141c3af2400000000000000057c18f841e08b76840000000000000002801838041738660400000000000000052fd1dc854a00c5e400000000000000033aea265b538c6a14000000000000000469605760db92ca040000000000000003d34f0ecef47436a400000000000000040e267ea87ad75b640000000000000003fcd519a04b81921400000000000000040081b5414301cf040000000000000003ffecf923679afcd4000000000000000400037d9b59eaf6b40000000000000003ffff54a352b83cf40000246139ca800
def cuts : List ℕ := [32, 48, 52, 53, 54, 56, 64, 80, 88, 96, 112, 120, 128]
theorem valid : checkPoly params data 0 cuts = true := by decide +kernel
theorem bound {x : ℝ} (a : 0≤x) (b : x≤1) : 0≤pEvalG params data x :=
 (checkPoly_sound params data 0 cuts valid x (by simpa [params] using a) (b.trans (by norm_num [params, show lastCut 0 cuts = 128 by rfl]))).1
theorem c0 : coefZG params data 0 = 2500000000000 := by decide +kernel
theorem c1 : coefZG params data 1 = -11775908281393 := by decide +kernel
theorem c2 : coefZG params data 2 = 0 := by decide +kernel
theorem c3 : coefZG params data 3 = 61408194506603 := by decide +kernel
theorem c4 : coefZG params data 4 = 0 := by decide +kernel
theorem c5 : coefZG params data 5 = -334723067301939 := by decide +kernel
theorem c6 : coefZG params data 6 = 0 := by decide +kernel
theorem c7 : coefZG params data 7 = 2281847743585520 := by decide +kernel
theorem c8 : coefZG params data 8 = 0 := by decide +kernel
theorem c9 : coefZG params data 9 = -14265501866256095 := by decide +kernel
theorem c10 : coefZG params data 10 = 0 := by decide +kernel
theorem c11 : coefZG params data 11 = 63727601732908470 := by decide +kernel
theorem c12 : coefZG params data 12 = 0 := by decide +kernel
theorem c13 : coefZG params data 13 = -201271182907456662 := by decide +kernel
theorem c14 : coefZG params data 14 = 0 := by decide +kernel
theorem c15 : coefZG params data 15 = 474572815328685216 := by decide +kernel
theorem c16 : coefZG params data 16 = 0 := by decide +kernel
theorem c17 : coefZG params data 17 = -887593518829615455 := by decide +kernel
theorem c18 : coefZG params data 18 = 0 := by decide +kernel
theorem c19 : coefZG params data 19 = 1368282608040938590 := by decide +kernel
theorem c20 : coefZG params data 20 = 0 := by decide +kernel
theorem c21 : coefZG params data 21 = -1728956195056417184 := by decide +kernel
theorem c22 : coefZG params data 22 = 0 := by decide +kernel
theorem c23 : coefZG params data 23 = 1711807130979841896 := by decide +kernel
theorem c24 : coefZG params data 24 = 0 := by decide +kernel
theorem c25 : coefZG params data 25 = -1244891047727973646 := by decide +kernel
theorem c26 : coefZG params data 26 = 0 := by decide +kernel
theorem c27 : coefZG params data 27 = 614075397091783200 := by decide +kernel
theorem c28 : coefZG params data 28 = 0 := by decide +kernel
theorem c29 : coefZG params data 29 = -181716188935323600 := by decide +kernel
theorem c30 : coefZG params data 30 = 0 := by decide +kernel
theorem c31 : coefZG params data 31 = 24228825191376480 := by decide +kernel
theorem identity (x : ℝ) : pEvalG params data x = 2500000000000 * (1 - ((2/1) * x) * (H (1 - ((2/1) * x)^2 / 2) + (0/1))) := by
  simp only [pEvalG,show params.n = 31 by rfl,Finset.sum_range_succ,Finset.sum_range_zero,c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31]
  norm_num [H] <;> ring
theorem proven {x : ℝ} (a : 0≤x) (b : x≤1) : ((2/1) * x) * (H (1 - ((2/1) * x)^2 / 2) + (0/1)) ≤ 1 :=
  sub_nonneg.mp (nonneg_of_mul_nonneg_right ((identity x) ▸ bound a b) (by norm_num : (0:ℝ)<2500000000000))
#print axioms proven
end T20.SepInitialBase
