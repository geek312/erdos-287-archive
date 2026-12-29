import Erdos287.Scheme9GRHIsolatedScales
import ChenTheorem.Lemma9.LinearSieve.RosserSieve

/-! Finite Rosser majorization and signed progression transfer on a five-row grid.
The expansion identities are required for every test function, before inserting
the von Mangoldt function. The remaining hypotheses are scalar budgets. -/
namespace Erdos287.Scheme10Far
open Finset Scheme5 Scheme9Isolation Chen.LinearSieve
open scoped Classical
noncomputable section
variable {m : ℕ}

def hit (F : Grid 1032 m) (φ : Fin 5 → Fin 1032) (n : ℕ) (g : Fin 5) (i : Fin m) : ℕ :=
  if Nat.Prime (F.slope (φ g) i * n + 1) then 1 else 0

private theorem hits_eq (F : Grid 1032 m) (φ : Fin 5 → Fin 1032) (n : ℕ) (g : Fin 5) :
    Counts F φ n g = ∑ i, hit F φ n g i := by
  simp [Counts, primeCounts, hit]

private theorem pair_hits_eq (F : Grid 1032 m) (φ : Fin 5 → Fin 1032) (n : ℕ) (g : Fin 5) :
    Counts F φ n g * (Counts F φ n g - 1) =
    ∑ i, ∑ j, if i = j then 0 else hit F φ n g i * hit F φ n g j := by
  apply Nat.add_right_cancel (m := Counts F φ n g)
  rw [show Counts F φ n g * (Counts F φ n g - 1) + Counts F φ n g =
      Counts F φ n g * Counts F φ n g by
    cases Counts F φ n g with
    | zero => decide
    | succ t => simp only [Nat.succ_sub_one]; ring]
  rw [hits_eq, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Finset.mul_sum]
  have diag : hit F φ n g i = ∑ j : Fin m, if i = j then hit F φ n g i else 0 := by simp
  conv_rhs => rhs; rw [diag]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro j _
  by_cases h : i = j
  · subst j
    simp [hit]
  · simp [h]

/-- With W the mass, every individual marked prime has weight at least
α W. Every ordered pair of distinct marks in a group has weight at most
β α² W. The normalized first moment is required to reach μ. -/
def LocalizedMoments (F : Grid 1032 m) (φ : Fin 5 → Fin 1032) (T : Finset ℕ)
    (w : ℕ → ℝ) (μ β α : ℝ) : Prop :=
  let W := ∑ n ∈ T, w n
  0 < W ∧ μ ≤ 5 * m * α ∧
  (∀ g i, α * W ≤ ∑ n ∈ T, w n * (hit F φ n g i : ℝ)) ∧
  (∀ g i j, i ≠ j →
      (∑ n ∈ T, w n * (hit F φ n g i : ℝ) * (hit F φ n g j : ℝ)) ≤ β * α^2 * W)

/-- Summing the off-diagonal estimate loses at most the factor m²
in each group. We do not need to exploit the extra saving (m-1)/m. -/
private theorem controlled_of_localized {F : Grid 1032 m} {φ : Fin 5 → Fin 1032}
    {T : Finset ℕ} {w : ℕ → ℝ} {μ β α : ℝ} (hμ : 0 < μ) (hβ : 0 ≤ β)
    (h : LocalizedMoments F φ T w μ β α) :
    ControlledMoments μ β T w (Counts F φ) := by
  let W := ∑ n ∈ T, w n
  let J := ∑ n ∈ T, w n * ((∑ g, Counts F φ n g : ℕ) : ℝ)
  let L := ∑ n ∈ T, w n *
    ((∑ g, Counts F φ n g * (Counts F φ n g - 1) : ℕ) : ℝ)
  obtain ⟨hw,hmean,hfirst,hpair⟩ := h
  change 0 < W at hw
  have first : 5 * (m : ℝ) * α * W ≤ J := by
    calc
      _ = ∑ _g : Fin 5, ∑ _i : Fin m, α * W := by simp; ring
      _ ≤ ∑ g, ∑ i, ∑ n ∈ T, w n * (hit F φ n g i : ℝ) :=
        sum_le_sum (fun g _ => sum_le_sum (fun i _ => hfirst g i))
      _ = J := by
        unfold J
        simp_rw [hits_eq, Nat.cast_sum, Finset.mul_sum]
        rw [Finset.sum_comm (s := T)]
        exact sum_congr rfl (fun _ _ => Finset.sum_comm)
  have pairs : L ≤ 5 * (m : ℝ)^2 * (β * α^2 * W) := by
    calc
      L = ∑ g, ∑ i, ∑ j, ∑ n ∈ T,
          w n * ((if i = j then 0 else hit F φ n g i * hit F φ n g j : ℕ) : ℝ) := by
        unfold L
        simp_rw [pair_hits_eq, Nat.cast_sum, Finset.mul_sum]
        rw [Finset.sum_comm (s := T)]
        refine sum_congr rfl ?_
        intro g _
        rw [Finset.sum_comm (s := T)]
        exact sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ ≤ ∑ _g : Fin 5, ∑ _i : Fin m, ∑ _j : Fin m, β * α^2 * W := by
        refine sum_le_sum fun g _ => sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
        by_cases hij : i = j
        · simp only [hij, if_true, Nat.cast_zero, mul_zero, sum_const_zero]
          positivity
        · simpa only [if_neg hij, Nat.cast_mul, ← mul_assoc] using hpair g i j hij
      _ = _ := by simp; ring
  change 0 < W ∧ μ * W ≤ J ∧ (5 : ℕ) * W * L ≤ β * J ^ 2
  have low := mul_le_mul_of_nonneg_right hmean hw.le
  refine ⟨hw, low.trans first, ?_⟩
  rw [Nat.cast_ofNat]
  calc
    _ ≤ 5 * W * (5 * (m : ℝ)^2 * (β * α^2 * W)) :=
      mul_le_mul_of_nonneg_left pairs (by positivity)
    _ = β * (5 * (m : ℝ) * α * W)^2 := by ring
    _ ≤ β * J ^ 2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ((mul_pos hμ hw).le.trans low) first _) hβ

/-- A signed finite decomposition, with separate endpoint and modulus per term. -/
structure Expansion where
  rows : Finset ℕ
  coef : ℕ → ℝ
  modulus : ℕ → ℕ
  residue : ℕ → ℕ
  bound : ℕ → ℕ

def Expansion.valid (E : Expansion) (X : ℕ) : Prop :=
  ∀ t ∈ E.rows, X ≤ E.bound t ∧ 1 ≤ E.modulus t ∧
    E.residue t < E.modulus t ∧ (E.residue t).Coprime (E.modulus t)

def Expansion.eval (E : Expansion) (h : ℕ → ℝ) : ℝ :=
  ∑ t ∈ E.rows, E.coef t *
    ∑ k ∈ (Icc 1 (E.bound t)).filter (fun k => k % E.modulus t = E.residue t), h k

def Expansion.principal (E : Expansion) : ℝ :=
  ∑ t ∈ E.rows, E.coef t * ((E.bound t:ℝ) / (E.modulus t).totient)

def Expansion.cost (E : Expansion) (C : ℝ) : ℝ :=
  ∑ t ∈ E.rows, |E.coef t| * (C * Real.sqrt (E.bound t) *
    Real.log ((E.modulus t:ℝ)*E.bound t)^2)

theorem signed_transfer {C : ℝ} {X : ℕ} (grh : GRHPrimeDiscrepancyBound C X)
    (E : Expansion) (ok : E.valid X) :
    |E.eval ArithmeticFunction.vonMangoldt - E.principal| ≤ E.cost C := by
  unfold Expansion.eval Expansion.principal Expansion.cost
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro t ht
  obtain ⟨hx,hq,ha,hc⟩ := ok t ht
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (grh.2 _ hx _ hq _ ha hc) (abs_nonneg _)

structure RosserCut where
  P : Finset ℕ
  prime : ∀ p ∈ P, Nat.Prime p
  z : ℕ
  D : ℝ
  level : 1 < D

def RosserCut.sift (R : RosserCut) (v : ℕ) : ℝ :=
  ∑ d ∈ v.divisors, rosserCoefficient R.P R.z true R.D d

theorem rosser_dominates (R : RosserCut) (v : ℕ) (hv : R.D ≤ v) :
    (if v.Prime then (1:ℝ) else 0) ≤ R.sift v := by
  have b := rosserCoefficient_isUpperMoebius R.P R.prime R.z R.D
  by_cases h : v.Prime
  · have one := b 1
    simp only [if_true,Nat.divisors_one,sum_singleton] at one
    rw [if_pos h,RosserCut.sift,h.divisors,sum_insert (by simpa using h.ne_one.symm),
      sum_singleton, rosserCoefficient_eq_zero_of_level R.P R.prime R.z true R.D R.level v hv,
      add_zero]
    exact one
  · rw [if_neg h]
    exact (by split <;> norm_num : (0:ℝ) ≤ if v=1 then 1 else 0).trans (b v)

def form (F : Grid 1032 m) (φ : Fin 5 → Fin 1032) (g : Fin 5) (i : Fin m) (n : ℕ) :=
  F.slope (φ g) i * n + 1

private theorem form_ge (F : Grid 1032 m) (φ : Fin 5 → Fin 1032)
    (g : Fin 5) (i : Fin m) (n : ℕ) : n ≤ form F φ g i n := by
  have hd := F.site_dvd (φ g) i
  have pos : 0 < F.U * (1 * F.Δ) :=
    Nat.mul_pos F.scale_pos (Nat.mul_pos (by decide) F.step_pos)
  have hp : 0 < F.slope (φ g) i :=
    Nat.div_pos (Nat.le_of_dvd pos hd) (F.site_bound _ _).1
  exact (Nat.le_mul_of_pos_left n hp).trans (Nat.le_succ _)

structure SelbergData (m : ℕ) where
  support : Finset (Fin 5 → Fin m → ℕ)
  coeff : (Fin 5 → Fin m → ℕ) → ℝ
  W : ℕ
  pos : 0 < W

def SelbergData.weight (Y : SelbergData m) (F : Grid 1032 m)
    (φ : Fin 5 → Fin 1032) (n : ℕ) : ℝ :=
  if Y.W ∣ n then (∑ d ∈ Y.support,
    if ∀ g i, d g i ∣ form F φ g i n then Y.coeff d else 0)^2 else 0

theorem weight_nonneg (Y : SelbergData m) (F : Grid 1032 m)
    (φ : Fin 5 → Fin 1032) (n : ℕ) : 0 ≤ Y.weight F φ n := by
  unfold SelbergData.weight
  split
  · exact sq_nonneg _
  · exact le_rfl

def tail (f : ℕ → ℕ) (n : ℕ) : ℝ :=
  if (f n).Prime then 0 else ArithmeticFunction.vonMangoldt (f n)

private theorem first_dom {F : Grid 1032 m} {φ : Fin 5 → Fin 1032} {n U : ℕ}
    {g : Fin 5} {i : Fin m} (hu : form F φ g i n ≤ U) :
    ArithmeticFunction.vonMangoldt (form F φ g i n) ≤
      (hit F φ n g i : ℝ) * Real.log U + tail (form F φ g i) n := by
  change ArithmeticFunction.vonMangoldt (form F φ g i n) ≤
    ((if (form F φ g i n).Prime then 1 else 0 : ℕ):ℝ) * _ + _
  unfold tail
  split
  · next h =>
    rw [ArithmeticFunction.vonMangoldt_apply_prime h,Nat.cast_one,one_mul,add_zero]
    exact Real.log_le_log (by exact_mod_cast h.pos) (by exact_mod_cast hu)
  · simp

private theorem pair_dom {F : Grid 1032 m} {φ : Fin 5 → Fin 1032}
    {n N : ℕ} (hn : 1<N) (hn' : N ≤ n) (g : Fin 5) (i j : Fin m)
    (R : RosserCut) (hD : R.D ≤ N) :
    (hit F φ n g i : ℝ) * (hit F φ n g j : ℝ) * Real.log N ≤
      R.sift (form F φ g j n) * ArithmeticFunction.vonMangoldt (form F φ g i n) := by
  have lo (a : Fin m) : N ≤ form F φ g a n := hn'.trans (form_ge _ _ _ _ _)
  have left : (hit F φ n g i:ℝ) * Real.log N ≤
      ArithmeticFunction.vonMangoldt (form F φ g i n) := by
    change ((if (form F φ g i n).Prime then 1 else 0 : ℕ):ℝ) * _ ≤ _
    split
    · next h =>
      rw [ArithmeticFunction.vonMangoldt_apply_prime h,Nat.cast_one,one_mul]
      exact Real.log_le_log (by exact_mod_cast (by omega : 0<N)) (by exact_mod_cast lo i)
    · rw [Nat.cast_zero,zero_mul]
      exact ArithmeticFunction.vonMangoldt_nonneg
  have right : (hit F φ n g j:ℝ) ≤ R.sift (form F φ g j n) := by
    have h := rosser_dominates R _ (hD.trans (Nat.cast_le.mpr (lo j)))
    change ((if (form F φ g j n).Prime then 1 else 0 : ℕ):ℝ) ≤ _
    by_cases hv : (form F φ g j n).Prime <;> simp [hv] at h ⊢ <;> exact h
  rw [mul_comm (hit F φ n g i:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_right right
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hn.le))) |>.trans
    (mul_le_mul_of_nonneg_left left ((Nat.cast_nonneg _).trans right))

/-- Prime-independent expansion of the first moment, including the
weighted cost of the nonprime prime powers. -/
def SiteBudget (C : ℝ) (X N U : ℕ) (w : ℕ → ℝ) (f : ℕ → ℕ) (α : ℝ) : Prop :=
  let T := sampleWindow N
  let W := ∑ n ∈ T, w n
  let H := α * W * Real.log U
  (∀ n ∈ T, f n ≤ U) ∧
  (∑ n ∈ T, w n * tail f n) ≤ H/2500 ∧
  ∃ E : Expansion, E.valid X ∧
    (∀ h : ℕ → ℝ, (∑ n ∈ T, w n * h (f n)) = E.eval h) ∧
    (1251/1250:ℝ) * H ≤ E.principal ∧ E.cost C ≤ H/2500

/-- The expansion is tested on the actual weight times the signed
divisor sum. Its two numerical bounds remain sieve obligations. -/
def PairBudget (C : ℝ) (X N : ℕ) (w : ℕ → ℝ) (f g : ℕ → ℕ) (α : ℝ) : Prop :=
  let T := sampleWindow N
  let W := ∑ n ∈ T, w n
  let H := α^2 * W * Real.log N
  ∃ R : RosserCut, R.D ≤ N ∧ ∃ E : Expansion, E.valid X ∧
    (∀ h : ℕ → ℝ, (∑ n ∈ T, w n * R.sift (g n) * h (f n)) = E.eval h) ∧
    E.principal ≤ (112/25:ℝ) * H ∧ E.cost C ≤ H/50

set_option maxHeartbeats 1200000 in
theorem farSupply_of_rosser {F : Grid 1032 m} {N₀ X : ℕ} {C : ℝ}
    (grh : GRHPrimeDiscrepancyBound C X)
    (budgets : ∀ j : Fin 1001, 20 ≤ j.val → ∀ N ≥ N₀, 1 < N ∧
      ∃ (Y : SelbergData m) (α : ℝ) (U : ℕ),
      let w := Y.weight F (far j)
      let z := form F (far j)
      1 < U ∧ 0 < (∑ n ∈ sampleWindow N, w n) ∧ 12 ≤ 5*m*α ∧
      (∀ g i, SiteBudget C X N U w (z g i) α) ∧
      (∀ g i k, i ≠ k → PairBudget C X N w (z g i) (z g k) α)) :
    FarSupply F N₀ := by
  intro j hj N hn
  obtain ⟨hN,Y,α,U,hU,hW,hmean,first,pair⟩ := budgets j hj N hn
  refine ⟨Y.weight F (far j), fun n _ => weight_nonneg Y F (far j) n,
    controlled_of_localized (α := α) (by norm_num) (by norm_num) ⟨hW,hmean,?_,?_⟩⟩
  · intro g i
    obtain ⟨hu,tailbound,E,valid,ident,principal,error⟩ := first g i
    have b := (abs_le.mp (signed_transfer grh E valid)).1
    have h := ident ArithmeticFunction.vonMangoldt
    have dom := sum_le_sum (s := sampleWindow N) fun n hn =>
      mul_le_mul_of_nonneg_left (first_dom (F := F) (φ := far j) (g := g) (i := i)
        (n := n) (hu n hn)) (weight_nonneg Y F (far j) n)
    simp only [mul_add, ← mul_assoc, sum_add_distrib, ← sum_mul] at dom
    apply le_of_mul_le_mul_right _ (Real.log_pos (show 1 < (U:ℝ) by exact_mod_cast hU))
    linarith only [b,h,principal,error,tailbound,dom]
  · intro g i k ne
    obtain ⟨R,hD,E,valid,ident,principal,error⟩ := pair g i k ne
    have b := (abs_le.mp (signed_transfer grh E valid)).2
    have h := ident ArithmeticFunction.vonMangoldt
    have dom := sum_le_sum (s := sampleWindow N) fun n hn =>
      mul_le_mul_of_nonneg_left (pair_dom (F := F) (φ := far j) hN
        (mem_Icc.mp hn).1 g i k R hD) (weight_nonneg Y F (far j) n)
    simp only [← mul_assoc, ← sum_mul] at dom
    apply le_of_mul_le_mul_right _ (Real.log_pos (show 1 < (N:ℝ) by exact_mod_cast hN))
    linarith only [b,h,dom,principal,error]

end
end Erdos287.Scheme10Far
