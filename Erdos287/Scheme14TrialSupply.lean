import Erdos287.Scheme14Frequent

namespace Erdos287.Scheme14
open Finset Filter Topology Real Scheme5 Scheme11GroupLimits Scheme13Supply
open Scheme13Product Scheme13VariableTest Scheme13Window Scheme13ContractedBridge
open Scheme13System Scheme13Pair
noncomputable section
set_option maxHeartbeats 1800000

def Abundant (G d m : ℕ) : Prop :=
  ∀ A : Fin G × Fin m → ℕ, (∀ z, 0 < A z) → Function.Injective A → ∀ s : Span,
    Frequent d A s

theorem half_supply {G d : ℕ} (hd : 0 < d) (hg : 4*d < G) :
    ∀ᶠ m : ℕ in atTop, 0 < m ∧ Abundant G d m := by
  obtain ⟨b,δ,μ,β,a,hb,hδ,hlt,hμ,hβ,gap,_,pass⟩ := arbitrary_pass hd hg
  filter_upwards [pass] with m hm
  obtain ⟨mp,hk,hw,p⟩ := hm
  refine ⟨mp,?_⟩
  intro A hpos hinj s
  have hS := ceiling_bound hw
  have hs := (zero_lt_one.trans hw).trans_le hS
  obtain ⟨n,strict⟩ := smooth_strict hs p
  have hh : breadth (G*m) a-1 ≤ 1/(δ/ceiling (G*m) a) := by
    rw [one_div,inv_div]
    exact (sub_le_self _ zero_le_one).trans (hS.trans (le_div_self hs.le hδ (by linarith)))
  obtain ⟨k,hk'⟩ : ∃ k, G*m=k+2 := ⟨G*m-2,by omega⟩
  rw [hk'] at hs hh strict
  have t := test_mapped (K:=k+2) (W:=breadth (k+2) a) (n:=n) hδ hs
  refine frequent_of_upper hd (by omega) mp hμ hβ.le gap (by rw [hk']; exact strict)
    (indexing hk') hpos hinj t hδ (by linarith) (mapped_I hδ hs hh)
    (mapped_J hδ hs hh) (mapped_C hδ hs hh) ?_
  intro g i j ne
  exact pair_upper (Nat.factorial_pos _)
    (fun D => system_comp (system hpos hinj D) (indexing hk')) t hδ hb hlt s
      ((indexing hk').symm.injective.ne (show (g,i) ≠ (g,j) by simp [ne]))

end
end Erdos287.Scheme14
