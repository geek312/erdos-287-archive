import Erdos287.Scheme15PoolCoincidence
import Erdos287.Scheme15PoolReplacement
import Erdos287.Scheme15RowBoxes
import Erdos287.Scheme15SmoothErrors

/-! High frequencies on a pool of safe divisors. The exceptional set of
frequencies is tested by a single anchor on the original product box.
For each prime power a separate conditioned box supplies a replacement.
No union bound over prime powers is needed. -/
namespace Erdos287.Scheme15Pool
open Finset Filter Real Scheme15Completion
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000

def reserved (M : ℕ) (F P : Finset ℕ) : Prop :=
  ∀ n : ℕ, Even n → M < 2*n → n < M → n ∣ Nat.lcmUpto (cut M) →
    n-1 ∉ F → n+1 ∉ F → n ∈ P

def badModes (M : ℕ) (P : Finset ℕ) (h : ℤ) :=
  P.filter (fun n : ℕ => (M:ℝ)^(-(1:ℝ)/3) ≤ |(h:ℝ)/n - round ((h:ℝ)/n)|)

theorem reject_bound {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ (F P : Finset ℕ) (h : ℤ),
    (∀ n ∈ F, Odd n → Scheme15Neighbor.huge M n) → reserved M F P →
    ((badModes M P h).card:ℝ) ≤ (M:ℝ)^((17:ℝ)/20) →
    ∀ (A B : Finset ℕ) (q : ℕ) (c : ℝ), 0 < q → q ≤ cut M → SupplyBox M q c A B →
      ((rejects A B (fits M h q)).card:ℝ) ≤ ε*M/q := by
  filter_upwards [failures he,eventually_gt_atTop 0] with M loss mp
  intro F P h hf keep thin A B q c qp limit boxdata
  have bound : (q:ℝ) ≤ (M:ℝ)^((1:ℝ)/10) :=
    (Nat.cast_le.mpr limit).trans (Nat.floor_le (by positivity))
  have pos : 0 < 9/10*(M:ℝ)^((1:ℝ)/4) := by positivity
  have a (j : ℕ) (hj : j ∈ A) :
      0 < j ∧ (j:ℝ) < (M:ℝ)^((1:ℝ)/4) / q ∧ Even (q*j) := by
    obtain ⟨l,u,e⟩ := boxdata.2.2.2.1 j hj
    exact ⟨Nat.cast_pos.mp (pos_of_mul_pos_right (pos.trans l) (Nat.cast_nonneg _)),u,e⟩
  have b (j : ℕ) (hj : j ∈ B) :
      0 < j ∧ (j:ℝ) < (M:ℝ)^((1:ℝ)/4) := by
    obtain ⟨l,u⟩ := boxdata.2.2.2.2.1 j hj
    exact ⟨Nat.cast_pos.mp (pos.trans l),u⟩
  refine loss F (badModes M P h) q A B hf thin qp bound a b _ (filter_subset _ _) ?_
  intro z hz
  obtain ⟨mem,fail⟩ := mem_filter.mp hz
  obtain ⟨l,u,d⟩ := boxdata.2.2.2.2.2 z mem
  refine ⟨l,u,?_⟩
  by_cases left : prod4 z q - 1 ∈ F
  · exact Or.inl left
  by_cases right : prod4 z q + 1 ∈ F
  · exact Or.inr (Or.inl right)
  have ev : Even (prod4 z q) := by
    have e := (a _ (mem_product.mp mem).1).2.2
    exact ((e.mul_right _).mul_right _).mul_right _
  exact Or.inr (Or.inr (mem_filter.mpr ⟨keep _ ev l u d left right,le_of_not_gt fail⟩))

/-- A large frequency sees more than M^(17/20) separated denominators. -/
theorem count :
    ∀ᶠ M : ℕ in atTop, ∀ (F P : Finset ℕ),
    (∀ n ∈ F, Odd n → Scheme15Neighbor.huge M n) →
    (∀ n : ℕ, Even n → M < 2*n → n < M → n ∣ Nat.lcmUpto (cut M) →
      n-1 ∉ F → n+1 ∉ F → n ∈ P) →
    ∀ h : ℤ, -(Nat.lcmUpto (cut M):ℤ) < 2*h → 2*h ≤ Nat.lcmUpto (cut M) →
    (M:ℝ)^((2:ℝ)/3) < |(h:ℝ)| →
    (M:ℝ)^((17:ℝ)/20) <
      ((P.filter (fun n : ℕ => (M:ℝ)^(-(1:ℝ)/3) ≤ |(h:ℝ)/n - round ((h:ℝ)/n)|)).card:ℝ) := by
  obtain ⟨c,hc,sets⟩ := boxes
  obtain ⟨ε,he,small,cheap⟩ := tolerances hc
  filter_upwards [sets,reject_bound he,eventually_ge_atTop 1000000000000] with M ub cost mp
  intro F P hf keep h lo hi large
  by_contra! thin
  have hm : 0 < M := by omega
  obtain ⟨A,B,base,special⟩ := ub
  have loss := cost F P h hf keep thin
  have one : 1 ≤ cut M :=
    Nat.le_floor (by
      rw [Nat.cast_one]
      exact one_le_rpow (by exact_mod_cast hm) (by norm_num))
  have initial : ((rejects A B (fits M h 1)).card:ℝ) ≤ ε*M := by
    simpa only [Nat.cast_one,div_one] using loss _ _ _ _ (by decide) one base
  obtain ⟨x,hx,good,paths⟩ := typical hm hc small base initial
  obtain ⟨np,nm⟩ := product_range base hx
  apply impossible np nm good lo hi large
  intro p k prime lim
  obtain ⟨E,T,sub,cond⟩ := special p k prime lim
  have qp := pow_pos prime.pos (k+1)
  obtain ⟨z,hz,hg,a,ha,route⟩ :=
    replacement hm qp hc cheap base paths sub cond (loss _ _ _ _ qp lim cond)
  exact common_dvd mp base hx sub cond hz hg ha route

end
end Erdos287.Scheme15Pool
