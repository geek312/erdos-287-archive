import Erdos287.Scheme16GreedyDefs
import Erdos287.Scheme16Resources
import Erdos287.Scheme16GreedyStep

namespace Erdos287.Scheme16Greedy
open Filter Real Finset Scheme14 Scheme14Digit Scheme15Completion
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000

variable {M N d : ℕ} {A P R D : Finset ℕ} {c : ℝ}

theorem from_reserve (C : ℝ) (hC : 1 ≤ C)
    (hres : ∃ K : ℕ, ∀ᶠ M : ℕ in atTop, Scheme16Pin.Reserve K M) : Complete C := by
  obtain ⟨K,res⟩ := hres
  obtain ⟨δ,dp,ok⟩ := Scheme16.fine_supply
  let ε := min (δ/8) (1/100000)
  have ep : 0 < ε := lt_min (by positivity) (by norm_num)
  have upper : 8*ε ≤ δ := by linarith only [show ε ≤ δ/8 from min_le_left _ _]
  refine ⟨K,?_⟩
  filter_upwards [res,ok,Scheme16.dense_mass,economy K ep,holes C hC ep]
    with M hreso supply lower econ few
  obtain ⟨R,rsz,sites,safe,d,N,dl,du,eq,run⟩ := hreso
  have v := econ R d N rsz dl du eq
  refine ⟨R,rsz,sites,safe,?_⟩
  intro A rs g size lo hi
  have good : ∃ S ⊆ Ioo (M/2) M, 8*ε*M ≤ (S.card:ℝ) ∧
      ∀ n ∈ S, Even n ∧ n ∣ Nat.lcmUpto (cut N) := by
    obtain ⟨S,sub,m,f⟩ := supply N v.cap'
    exact ⟨S,sub,(mul_le_mul_of_nonneg_right upper (Nat.cast_nonneg _)).trans m,f⟩
  obtain ⟨P,Q,ps,qs,a,b⟩ := disjoint_pools v.mp v.large (min_le_right _ _) v.reserve
    (size.trans few) lower good
  exact assemble v ps qs a b (fun z hz => ⟨rs z hz,(sites z hz).2.2.1⟩) run g lo hi

end
end Erdos287.Scheme16Greedy
