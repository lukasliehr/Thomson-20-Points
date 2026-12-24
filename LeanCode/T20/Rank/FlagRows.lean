import T20.FaceEnum
namespace T20.Rank.Traverse
noncomputable section

def covered (u v : ℕ) := (u &&& v == u) && (u &&& (v >>> 16) == u)

def compatible (cells : Fin 128 → ℕ) (left right : Fin 129 → ℕ) :=
  FaceEnum.all fun j : Fin 128 =>
    let u := cells j
    u==0 || (covered u (left j.castSucc) && covered u (left j.succ) &&
      covered u (right j.castSucc) && covered u (right j.succ))

end
end T20.Rank.Traverse
