import Erdos287.Scheme14ThreeAGrowth

/-! Effective distribution with a divisor weight on the actual progression moduli.
The assumption mentions neither sieve weights nor prime pairs. -/
namespace Erdos287.Scheme14ThreeAError
open Real Finset Erdos287GapTheory.AffineSieve LocalModel
open Scheme11Grouped Scheme12AuxRows Scheme13Price Scheme13BasicRows
open Scheme12FarCDF (dy dy_pos dy_mono dy_add)
open Scheme14ThreeAGrowth Scheme12Fibers Scheme12PairCost
open Scheme11SelbergAux (coeff coeff_bound)
open scoped Classical
noncomputable section

def dimension : ℕ := 3*2^120
def saving : ℕ := 2^11002
def moduli (N : ℕ) := Icc 1 ⌊(N:ℝ)^((95:ℝ)/100)⌋₊
def divisorWeight (q : ℕ) := (3*(dimension:ℝ))^q.primeFactors.card
def budget (N : ℕ) := (N:ℝ)/(1+log N)^saving

/-- A quantitative weighted distribution estimate for primes on affine intervals.
The main term counts the full affine span, including a final interval of length a. -/
def ExplicitDistribution : Prop :=
  ∀ (N : ℕ), dy 39999 ≤ log N → ∀ (a : ℕ), 0 < a → log a ≤ dy 10000 →
    ∃ E : ℕ → ℝ, (∀ q, 0 ≤ E q) ∧
      (∀ q ∈ moduli N, ∀ b < q, Nat.Coprime b q →
        |(∑ k ∈ (Ioc (a*N) (a*lengthEnd N+1)).filter (fun k => k ≡ b [MOD q]), thetaAt k) -
           spanLen N (lengthEnd N) * (a:ℝ) / q.totient| ≤ E q) ∧
      (∑ q ∈ moduli N, divisorWeight q * E q) ≤ budget N

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → ℕ} {i j : ι}
  {d e : ι → ℕ} {P T N L U a r u : ℕ} {R B : ℝ} {E : ℕ → ℝ}

def charge (E : ℕ → ℝ) (a P : ℕ) (d e : ι → ℕ) (t : ℕ) :=
  if allowed d e P t then E (a * modulus d e P t) else 0

def total (l : (ι → ℕ) → ℝ) (i j : ι) (P T : ℕ) (R : ℝ) (a : ℕ) (E : ℕ → ℝ) : ℝ :=
  ∑ d ∈ marked T P i j, ∑ e ∈ marked T P i j,
    ∑ r ∈ Icc 1 ⌊R⌋₊, ∑ u ∈ Icc 1 ⌊R⌋₊,
      |l d * l e * (coeff P R r * coeff P R u)| * charge E a P d e (Nat.lcm r u)

theorem split_total (l : (ι → ℕ) → ℝ) (i j : ι) (T P : ℕ) (R : ℝ) (a : ℕ) (E : ℕ → ℝ) :
    total l i j P T R a E =
      ∑ v ∈ terms i j T P R, amp l P R v * E (a*P*qpart v) := by
  rw [terms,sum_filter]
  simp only [sum_product,total,amp,qpart,charge,modulus,Nat.mul_assoc]
  refine sum_congr rfl fun d _ => sum_congr rfl fun e _ =>
    sum_congr rfl fun r _ => sum_congr rfl fun u _ => ?_
  by_cases hr : coeff P R r = 0
  · simp [hr]
  by_cases hu : coeff P R u = 0
  · simp [hu]
  by_cases h : allowed d e P (Nat.lcm r u) <;> simp [hr,hu,h]

theorem fiber_card {D q : ℕ} (hD : 0 < D) (hq : 0 < q) (hk : Fintype.card ι = dimension)
    (S : Finset (Quad ι)) (hs : ∀ v ∈ S, Active i j T P v)
    (he : ∀ v ∈ S, D*qpart v = q) : (S.card:ℝ) ≤ divisorWeight q := by
  by_cases a : S.Nonempty
  · obtain ⟨w,hw⟩ := a
    have b : ∀ v ∈ S, qpart v = qpart w :=
      fun v hv => Nat.eq_of_mul_eq_mul_left hD ((he v hv).trans (he w hw).symm)
    have p := Scheme12Fibers.multiplicity S hs b
    have dv : qpart w ∣ q := ⟨D, (he w hw).symm.trans (Nat.mul_comm _ _)⟩
    rw [hk] at p
    have m := card_le_card (Nat.primeFactors_mono dv hq.ne')
    unfold divisorWeight
    exact_mod_cast p.trans (Nat.pow_le_pow_right
      (show 0 < 3*dimension from Nat.mul_pos (by decide) (Nat.mul_pos (by decide) (pow_pos (by decide) _))) m)
  · rw [not_nonempty_iff_eq_empty.mp a,card_empty,Nat.cast_zero]
    unfold divisorWeight
    positivity

theorem total_bound (hk : Fintype.card ι = dimension) (hp : 0 < a*P)
    (cap : a*P*(T^2*⌊R⌋₊^2) ≤ ⌊(N:ℝ)^((95:ℝ)/100)⌋₊)
    (he : ∀ q, 0 ≤ E q) (hs : (∑ q ∈ moduli N,divisorWeight q * E q) ≤ budget N)
    (hR : 1 ≤ R) (l : (ι → ℕ) → ℝ) (hB : 0 ≤ B)
    (hl : ∀ d∈support T P, |l d| ≤ B) :
    total l i j P T R a E ≤ B^2 * budget N := by
  let S := terms i j T P R
  let f := fun v : Quad ι => a*P*qpart v
  have sub (v) (hv : v ∈ S) : f v ∈ moduli N := by
    obtain ⟨ac,h⟩ := term_info hv
    exact mem_Icc.mpr ⟨Nat.mul_pos hp (Nat.pos_of_ne_zero ac.2.2.2.ne_zero),
      (Nat.mul_le_mul_left _ h).trans cap⟩
  rw [split_total]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (sq_nonneg B))
  rw [← sum_fiberwise_of_maps_to (t:=moduli N) sub,mul_sum]
  refine sum_le_sum fun q hq => ?_
  let F := S.filter (fun v => f v = q)
  have b : (F.card:ℝ) ≤ divisorWeight q :=
    fiber_card hp (mem_Icc.mp hq).1 hk F
      (fun _ h => (term_info (mem_filter.mp h).1).1) (fun _ h => (mem_filter.mp h).2)
  refine le_trans (b:=∑ _ ∈ F,B^2*E q) (sum_le_sum fun v hv => ?_) ?_
  · have eq : a*P*qpart v = q := (mem_filter.mp hv).2
    rw [eq]
    apply mul_le_mul_of_nonneg_right _ (he _)
    have info := (term_info (mem_filter.mp hv).1).1
    rw [amp,abs_mul,abs_mul,abs_mul,pow_two]
    exact (mul_le_of_le_one_right (by positivity)
      (mul_le_one₀ (coeff_bound P hR _) (abs_nonneg _) (coeff_bound P hR _))).trans
      (mul_le_mul (hl _ (mem_filter.mp info.1).1) (hl _ (mem_filter.mp info.2.1).1)
        (abs_nonneg _) hB)
  · rw [sum_const,nsmul_eq_mul,mul_left_comm _ (B^2)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right b (he q)) (sq_nonneg B)

structure Context (a P T N : ℕ) (R : ℝ) (E : ℕ → ℝ) : Prop where
  ne : 0 < a*P
  rp : 1 ≤ R
  cap : a*P*(T^2*⌊R⌋₊^2) ≤ ⌊(N:ℝ)^((95:ℝ)/100)⌋₊
  nn : ∀ q, 0 ≤ E q
  law : ∀ q ∈ moduli N, ∀ b < q, Nat.Coprime b q →
        |(∑ k ∈ (Ioc (a*N) (a*lengthEnd N+1)).filter (fun k => k ≡ b [MOD q]), thetaAt k) -
           spanLen N (lengthEnd N) * (a:ℝ) / q.totient| ≤ E q
  limit : (∑ q ∈ moduli N, divisorWeight q * E q) ≤ budget N

theorem Context.price {q b D : ℕ} (c : Context a P T N R E)
    (hq : q ≤ a*(P*(T^2*⌊R⌋₊^2))) (hb : b < q) (hc : b.Coprime q)
    (hφ : q.totient = a * (P.totient * D)) :
    |(∑ k ∈ (Ioc (a*N) (a*lengthEnd N+1)).filter (fun k => k ≡ b [MOD q]),thetaAt k) -
      spanLen N (lengthEnd N) / P.totient * (1/(D:ℝ))| ≤ E q := by
  have ap : 0 < a := Nat.pos_of_dvd_of_pos (dvd_mul_right _ _) c.ne
  rw [← Nat.mul_assoc] at hq
  have t := c.law q (mem_Icc.mpr ⟨Nat.zero_lt_of_lt hb,hq.trans c.cap⟩) b hb hc
  rw [hφ,Nat.cast_mul,Nat.cast_mul,mul_comm (a:ℝ) ((P.totient:ℝ)*D),mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr ap.ne')] at t
  simpa only [div_eq_mul_inv,mul_inv,one_mul,mul_assoc,mul_comm,mul_left_comm] using t

end
end Erdos287.Scheme14ThreeAError
