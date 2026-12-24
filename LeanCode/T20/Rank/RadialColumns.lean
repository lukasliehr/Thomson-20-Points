import T20.Rank.RadialDigits0
import T20.Rank.RadialDigits1
import T20.Rank.RadialDigits2
import T20.Rank.RadialDigits3
import T20.Rank.RadialDigits4
import T20.Rank.RadialDigits5
namespace T20.Rank.Radial
theorem bindings (s : Fin 47) : Bind s := by
  fin_cases s
  · exact bind0
  · exact bind1
  · exact bind2
  · exact bind3
  · exact bind4
  · exact bind5
  · exact bind6
  · exact bind7
  · exact bind8
  · exact bind9
  · exact bind10
  · exact bind11
  · exact bind12
  · exact bind13
  · exact bind14
  · exact bind15
  · exact bind16
  · exact bind17
  · exact bind18
  · exact bind19
  · exact bind20
  · exact bind21
  · exact bind22
  · exact bind23
  · exact bind24
  · exact bind25
  · exact bind26
  · exact bind27
  · exact bind28
  · exact bind29
  · exact bind30
  · exact bind31
  · exact bind32
  · exact bind33
  · exact bind34
  · exact bind35
  · exact bind36
  · exact bind37
  · exact bind38
  · exact bind39
  · exact bind40
  · exact bind41
  · exact bind42
  · exact bind43
  · exact bind44
  · exact bind45
  · exact bind46
theorem column_entry (i : Fin 5933) (l : Fin 7) : (CAP.slot 80 (cols l) i.val:ℤ)-(Pair.bias:ℤ)=sample i l := by
  let j : Fin (min 128 (5933-128*(idx i).val)) := ⟨i.val%128,by dsimp [idx]; omega⟩
  have h := bindings (idx i) j l
  rwa [show 128*(idx i).val+j.val=i.val from Nat.div_add_mod _ _] at h
#print axioms column_entry
end T20.Rank.Radial
