import Erdos287.Scheme15A3Chain
import Erdos287.Scheme16MITMSize
import Erdos287.Scheme16MITMUpper
import Erdos287.Scheme16MITMLower

/-! The new windows overlap at the join between the two searches.
The first chain covers the full new range without any previous windows. -/
namespace Erdos287.Scheme16MITM
open Finset Scheme4 Scheme15A3
set_option maxHeartbeats 400000
set_option maxRecDepth 48000

def witnesses : List Witness := [v00,v01,v02,v03,v04,v05,v06,v07]

theorem genuine_mitm_windows : ∀ a ∈ witnesses, Genuine a := by
  intro a ha
  simp only [witnesses,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact v00_genuine
  · exact v01_genuine
  · exact v02_genuine
  · exact v03_genuine
  · exact v04_genuine
  · exact v05_genuine
  · exact v06_genuine
  · exact v07_genuine

theorem mitm_only_chain : ∀ M ∈ Icc 25129285 1000000000, ¬ ExceptionalMax M := by
  intro M hm ex
  obtain ⟨lo,u0⟩ := mem_Icc.mp hm
  have u1 : M ≤ 490932655 :=
    Nat.le_of_lt_succ (lt_of_not_ge (fun l => v00_exclude l u0 ex))
  have u2 : M ≤ 335649783 :=
    Nat.le_of_lt_succ (lt_of_not_ge (fun l => v01_exclude l u1 ex))
  have u3 : M ≤ 181709391 :=
    Nat.le_of_lt_succ (lt_of_not_ge (fun l => v02_exclude l u2 ex))
  have u4 : M ≤ 124714158 :=
    Nat.le_of_lt_succ (lt_of_not_ge (fun l => v03_exclude l (u3.trans (by decide)) ex))
  have u5 : M ≤ 101970620 :=
    Nat.le_of_lt_succ (lt_of_not_ge (fun l => v04_exclude l u4 ex))
  have u6 : M ≤ 83377220 :=
    Nat.le_of_lt_succ (lt_of_not_ge (fun l => v05_exclude l u5 ex))
  have u7 : M ≤ 51374264 :=
    Nat.le_of_lt_succ (lt_of_not_ge (fun l => v06_exclude l u6 ex))
  exact v07_exclude lo u7 ex

theorem a3_mitm_extended_chain : ∀ M ∈ Icc 13045 1000000000, ¬ ExceptionalMax M := by
  intro M hm
  obtain ⟨lo,hi⟩ := mem_Icc.mp hm
  by_cases h : M ≤ 50000000
  · exact a3_five_prime_chain_13045_50000000 M (mem_Icc.mpr ⟨lo,h⟩)
  exact mitm_only_chain M (mem_Icc.mpr ⟨by omega,hi⟩)

end Erdos287.Scheme16MITM
