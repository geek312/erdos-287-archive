import Erdos287PrimeTheory.EbadiLocalSupply
namespace Erdos287PrimeTheory.EbadiLocal
open Finset Filter Real ShiftedPairVariance
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000

open MeasureTheory AddCircle
open private poly continuous_poly poly_coeff int_cont parseval memLp_cont from Erdos287PrimeTheory.ShiftedPairVariance
local notation "μ₀" => (@haarAddCircle 1 inferInstance)

def weighted (S : Finset ℕ) (w : ℕ → ℝ) := poly S (fun m => (m:ℤ)) (fun m => (w m:ℂ))

def primePart (Q : Finset ℕ) := poly Q (fun q => -2*(q:ℤ)) (fun _ => 1)

def corr (Q S : Finset ℕ) (w : ℕ → ℝ) (h : ℕ) :=
  ∑ q ∈ Q, ∑ m ∈ S, if (m:ℤ) - 2*(q:ℤ) = h then w m else 0

theorem corr_coeff (Q S : Finset ℕ) (w : ℕ → ℝ) (h : ℕ) :
    fourierCoeff (fun x => weighted S w x * primePart Q x) h = (corr Q S w h:ℂ) := by
  let pairs := Q ×ˢ S
  let k := fun u : ℕ × ℕ => (u.2:ℤ) - 2*(u.1:ℤ)
  let a := fun u : ℕ × ℕ => (w u.2:ℂ)
  have prod : (fun x => weighted S w x * primePart Q x) = poly pairs k a := by
    funext x
    unfold weighted primePart poly
    simp only [pairs,sum_product,mul_sum,sum_mul,k,a,one_mul]
    apply sum_congr rfl
    intro q _
    apply sum_congr rfl
    intro m _
    rw [show (m:ℤ) - 2*(q:ℤ) = m + (-2*(q:ℤ)) by ring, fourier_add]
    ring
  rw [prod,poly_coeff]
  simp [pairs,sum_product,corr,k,a,apply_ite]

theorem prime_energy (Q : Finset ℕ) :
    (∫ x, ‖primePart Q x‖^2 ∂μ₀) = (Q.card:ℝ) := by
  let k := fun q : ℕ => -2*(q:ℤ)
  have inj : Function.Injective k := by intro u v hv; dsimp [k] at hv; omega
  have H := (parseval (memLp_cont (continuous_poly Q k (fun _ => 1)))).tsum_eq
  change (∫ x, ‖poly Q k (fun _ => 1) x‖^2 ∂μ₀) = _
  rw [← H, tsum_eq_sum (s := Q.image k)]
  · rw [Finset.sum_image (fun _ _ _ _ he => inj he)]
    have c : (Q.card:ℝ) = ∑ _q ∈ Q, (1:ℝ) := by simp
    rw [c]
    apply sum_congr rfl
    intro q hq
    rw [poly_coeff,Finset.sum_eq_single q]
    · simp
    · intro b _ hb
      exact if_neg (fun he => hb (inj he))
    · simp [hq]
  · intro h hh
    rw [poly_coeff,Finset.sum_eq_zero]
    · simp
    · intro q hq
      exact if_neg (fun he => hh (mem_image.mpr ⟨q,hq,he⟩))

theorem bessel (T Q S : Finset ℕ) (w : ℕ → ℝ) :
    ∑ h ∈ T, corr Q S w h ^ 2 ≤ ∫ x, ‖weighted S w x‖^2*‖primePart Q x‖^2 ∂μ₀ := by
  have ct : Continuous (fun x => weighted S w x * primePart Q x) :=
    (continuous_poly ..).mul (continuous_poly ..)
  have v := parseval (memLp_cont ct)
  have inj : Function.Injective (fun m:ℕ => (m:ℤ)) := Nat.cast_injective
  have b := (v.summable.comp_injective inj).sum_le_tsum T (fun _ _ => sq_nonneg _)
  have z := b.trans ((tsum_comp_le_tsum_of_inj v.summable (fun _ => sq_nonneg _) inj).trans v.tsum_eq.le)
  simpa only [Function.comp_apply,corr_coeff,Complex.norm_real,Real.norm_eq_abs,sq_abs,norm_mul,mul_pow] using z

theorem localized_bessel (T J : Finset ℕ) (Q S : ℕ → Finset ℕ) (w : ℕ → ℝ) :
    ∑ h ∈ T, (∑ j ∈ J, corr (Q j) (S j) w h)^2 ≤
      J.card * ∑ j ∈ J, ∫ x, ‖weighted (S j) w x‖^2*‖primePart (Q j) x‖^2 ∂μ₀ := by
  refine (sum_le_sum fun h _ => sq_sum_le_card_mul_sum_sq (s:=J)
      (f:=fun j => corr (Q j) (S j) w h)).trans ?_
  rw [← mul_sum,sum_comm]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => bessel ..) (by positivity)

theorem localized_bessel_bound (T J : Finset ℕ) (Q S : ℕ → Finset ℕ) (w : ℕ → ℝ)
    (K : ℕ → ℝ) (u : ∀ j ∈ J, ∀ x, ‖weighted (S j) w x‖ ≤ K j) :
    ∑ h ∈ T, (∑ j ∈ J, corr (Q j) (S j) w h)^2 ≤
      J.card * ∑ j ∈ J, K j ^ 2 * (Q j).card := by
  refine (localized_bessel ..).trans (mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by positivity))
  intro j hj
  have ct : Continuous (fun x => weighted (S j) w x * primePart (Q j) x) :=
    (continuous_poly ..).mul (continuous_poly ..)
  have u₁ := (memLp_cont ct).integrable_norm_pow' (p:=2)
  simp only [norm_mul,mul_pow] at u₁
  have lo : MemLp (primePart (Q j)) 2 μ₀ := memLp_cont (continuous_poly ..)
  rw [←prime_energy,←integral_const_mul]
  apply integral_mono u₁ ((lo.integrable_norm_pow' (p:=2)).const_mul _)
  intro x
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (u j hj x) 2) (sq_nonneg _)

end
end Erdos287PrimeTheory.EbadiLocal

