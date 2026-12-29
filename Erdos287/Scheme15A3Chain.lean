import Erdos287.Scheme15A3Top
import Erdos287.Scheme15A3Second
import Erdos287.Scheme15A3Third
import Erdos287.Scheme15A3Fourth
import Erdos287.Scheme15A3Last

/-! The decreasing upper bounds are the complements of the previous
closed windows. Every witness is checked in the kernel. -/
namespace Erdos287.Scheme15A3
set_option maxHeartbeats 400000
set_option maxRecDepth 24000

def chain : List Witness :=
  [w00,w01,w02,w03,w04,w05,w06,w07,w08,w09,w10,w11,w12,
    w13,w14,w15,w16,w17,w18,w19,w20,w21,w22,w23,w24,w25]

theorem five_distinct_without_pair : ∀ a ∈ chain, NoPair a := by
  intro a ha
  simp only [chain,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact w00_ready.1
  · exact w01_ready.1
  · exact w02_ready.1
  · exact w03_ready.1
  · exact w04_ready.1
  · exact w05_ready.1
  · exact w06_ready.1
  · exact w07_ready.1
  · exact w08_ready.1
  · exact w09_ready.1
  · exact w10_ready.1
  · exact w11_ready.1
  · exact w12_ready.1
  · exact w13_ready.1
  · exact w14_ready.1
  · exact w15_ready.1
  · exact w16_ready.1
  · exact w17_ready.1
  · exact w18_ready.1
  · exact w19_ready.1
  · exact w20_ready.1
  · exact w21_ready.1
  · exact w22_ready.1
  · exact w23_ready.1
  · exact w24_ready.1
  · exact w25_ready.1

theorem a3_five_prime_chain_13045_50000000 :
    ∀ M ∈ Finset.Icc 13045 50000000, ¬ ExceptionalMax M := by
  intro M h ex
  obtain ⟨lo,u0⟩ := Finset.mem_Icc.mp h
  have u1 : M ≤ 30726806 :=
    Nat.le_of_lt_succ (lt_of_not_ge (fun l => w00_exclude l u0 ex))
  have u2 : M ≤ 27215178 :=
    Nat.le_of_lt_succ (lt_of_not_ge (fun l => w01_exclude l u1 ex))
  have u3 : M ≤ 22341446 :=
    Nat.le_of_lt_succ (lt_of_not_ge (fun l => w02_exclude l u2 ex))
  have u4 : M ≤ 17206093 :=
    Nat.le_of_lt_succ (lt_of_not_ge (fun l => w03_exclude l u3 ex))
  have u5 : M ≤ 14126913 :=
    Nat.le_of_lt_succ (lt_of_not_ge (fun l => w04_exclude l u4 ex))
  have u6 : M ≤ 12204051 :=
    Nat.le_of_lt_succ (lt_of_not_ge (fun l => w05_exclude l u5 ex))
  have u7 : M ≤ 5547314 :=
    Nat.le_of_lt_succ (lt_of_not_ge (fun l => w06_exclude l u6 ex))
  have u8 : M ≤ 3707602 :=
    Nat.le_of_lt_succ (lt_of_not_ge (fun l => w07_exclude l u7 ex))
  have u9 : M ≤ 2272085 :=
    Nat.le_of_lt_succ (lt_of_not_ge (fun l => w08_exclude l u8 ex))
  have u10 : M ≤ 1315568 :=
    Nat.le_of_lt_succ (lt_of_not_ge (fun l => w09_exclude l u9 ex))
  have u11 : M ≤ 757905 :=
    Nat.le_of_lt_succ (lt_of_not_ge (fun l => w10_exclude l u10 ex))
  have u12 : M ≤ 379717 :=
    Nat.le_of_lt_succ (lt_of_not_ge (fun l => w11_exclude l u11 ex))
  have u13 : M ≤ 266834 :=
    Nat.le_of_lt_succ (lt_of_not_ge (fun l => w12_exclude l u12 ex))
  have u14 : M ≤ 240891 :=
    Nat.le_of_lt_succ (lt_of_not_ge (fun l => w13_exclude l u13 ex))
  have u15 : M ≤ 160202 :=
    Nat.le_of_lt_succ (lt_of_not_ge (fun l => w14_exclude l u14 ex))
  have u16 : M ≤ 97761 :=
    Nat.le_of_lt_succ (lt_of_not_ge (fun l => w15_exclude l u15 ex))
  have u17 : M ≤ 83428 :=
    Nat.le_of_lt_succ (lt_of_not_ge (fun l => w16_exclude l u16 ex))
  have u18 : M ≤ 77721 :=
    Nat.le_of_lt_succ (lt_of_not_ge (fun l => w17_exclude l u17 ex))
  have u19 : M ≤ 69534 :=
    Nat.le_of_lt_succ (lt_of_not_ge (fun l => w18_exclude l u18 ex))
  have u20 : M ≤ 51195 :=
    Nat.le_of_lt_succ (lt_of_not_ge (fun l => w19_exclude l u19 ex))
  have u21 : M ≤ 45614 :=
    Nat.le_of_lt_succ (lt_of_not_ge (fun l => w20_exclude l u20 ex))
  have u22 : M ≤ 35823 :=
    Nat.le_of_lt_succ (lt_of_not_ge (fun l => w21_exclude l u21 ex))
  have u23 : M ≤ 32598 :=
    Nat.le_of_lt_succ (lt_of_not_ge (fun l => w22_exclude l u22 ex))
  have u24 : M ≤ 27954 :=
    Nat.le_of_lt_succ (lt_of_not_ge (fun l => w23_exclude l u23 ex))
  have u25 : M ≤ 21541 :=
    Nat.le_of_lt_succ (lt_of_not_ge (fun l => w24_exclude l u24 ex))
  exact w25_exclude lo u25 ex

end Erdos287.Scheme15A3
