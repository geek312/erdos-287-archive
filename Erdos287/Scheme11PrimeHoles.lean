import Erdos287.Scheme10MaynardMass
import Mathlib.NumberTheory.Harmonic.Bounds

/-! A uniform count of distinct multiples of large primes in (9M/20,M].
The multiplier cutoff can vary with M. -/
namespace Erdos287.Scheme11PrimeHoles
open Finset Filter

private def band (M j : ℕ) : Finset ℕ :=
  (M / j).primesLE \ (9*M / (20*j)).primesLE

private theorem band_mem {M j p : ℕ} (hj : 0 < j) (hp : p ∈ band M j) :
    p.Prime ∧ 9*M < 20*j*p ∧ j*p ≤ M := by
  obtain ⟨h,hn⟩ := mem_sdiff.mp hp
  obtain ⟨u,pr⟩ := Nat.mem_primesLE.mp h
  have l : 9*M/(20*j) < p :=
    lt_of_not_ge fun h => hn (Nat.mem_primesLE.mpr ⟨h,pr⟩)
  rw [mul_comm (20*j),mul_comm j]
  exact ⟨pr,(Nat.div_lt_iff_lt_mul (by positivity)).mp l,(Nat.le_div_iff_mul_le hj).mp u⟩

private theorem band_count :
    ∃ N₀ : ℕ, ∀ M j : ℕ, 0 < j → N₀*j ≤ M →
      (54:ℝ)/100 * M * (j:ℝ)⁻¹ ≤ ((band M j).card:ℝ) * Real.log M := by
  obtain ⟨n₀,h⟩ := eventually_atTop.mp
    (Scheme10Mass.theta_error (show (0:ℝ) < 1/1000 by norm_num))
  refine ⟨200+3*n₀,fun M j hj hM => ?_⟩
  let L := 9*M/(20*j)
  let U := M/j
  have h₀ : n₀ ≤ L := by
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    nlinarith only [hM,Nat.zero_le j,Nat.zero_le (n₀*j)]
  have hL : 20*(L*j) ≤ 9*M := by
    rw [←mul_assoc,mul_comm 20,mul_assoc]
    exact Nat.div_mul_le_self _ _
  have hU : L ≤ U := (Nat.le_div_iff_mul_le hj).mpr (by omega)
  have hU' : 0 < U := by
    apply (Nat.le_div_iff_mul_le hj).mpr
    nlinarith only [hM,Nat.zero_le j,Nat.zero_le (n₀*j)]
  have hsub : L.primesLE ⊆ U.primesLE := fun p hp =>
    Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans hU,(Nat.mem_primesLE.mp hp).2⟩
  have hcard : ((band M j).card:ℝ) = (U.primeCounting:ℝ) - L.primeCounting := by
    unfold band
    rw [card_sdiff_of_subset hsub,Nat.cast_sub (card_le_card hsub),
      Nat.primesLE_card_eq_primeCounting,Nat.primesLE_card_eq_primeCounting]
  have logle : Real.log U ≤ Real.log M :=
    Real.log_le_log (by exact_mod_cast hU') (by exact_mod_cast Nat.div_le_self M j)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left logle (Nat.cast_nonneg _))
  rw [hcard]
  refine le_trans ?_ (Scheme10Mass.theta_window hU)
  have lo := (abs_le.mp (h U (h₀.trans hU))).1
  have hi := (abs_le.mp (h L h₀)).2
  have hup : (M:ℝ) < (j:ℝ) * (U+1:ℝ) := by exact_mod_cast Nat.lt_mul_div_succ M hj
  have hlow : 20*((L:ℝ)*j) ≤ 9*M := by exact_mod_cast hL
  have ratio : 200*(j:ℝ) ≤ M := by
    exact_mod_cast (show 200*j ≤ M from (Nat.mul_le_mul_right j (Nat.le_add_right _ _)).trans hM)
  have jp : (0:ℝ) < j := by exact_mod_cast hj
  rw [←div_eq_mul_inv, div_le_iff₀ jp]
  linarith only [hup,hlow,ratio, mul_le_mul_of_nonneg_right lo jp.le,
    mul_le_mul_of_nonneg_right hi jp.le]

/-- Distinct multipliers of the indicated primes cannot collide, since
each prime is larger than the entire range of multipliers. -/
theorem many_holes : ∃ N₀ : ℕ, ∀ M T : ℕ, 0 < T → N₀*T ≤ M → 3*T^2 ≤ M →
    ∃ H : Finset ℕ, (∀ n ∈ H, 9*M < 20*n ∧ n ≤ M ∧
      ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ 9*M < 20*T*p) ∧
      (54:ℝ)/100 * M * Real.log (T+1:ℝ) ≤ (H.card:ℝ) * Real.log M := by
  obtain ⟨N₀,h⟩ := band_count
  refine ⟨N₀,fun M T _ hM hT => ?_⟩
  let S : Finset ((_:ℕ) × ℕ) := (Icc 1 T).sigma (band M)
  let f : ((_:ℕ) × ℕ) → ℕ := fun a => a.1 * a.2
  have good : ∀ a ∈ S, 0 < a.1 ∧ a.1 ≤ T ∧ a.2.Prime ∧
      9*M < 20*f a ∧ f a ≤ M ∧ 9*M < 20*T*a.2 := by
    intro a ha
    obtain ⟨hj,hp⟩ := mem_sigma.mp ha
    obtain ⟨jp,jt⟩ := mem_Icc.mp hj
    obtain ⟨pr,lo,hi⟩ := band_mem jp hp
    exact ⟨jp,jt,pr,by simpa only [f,mul_assoc] using lo,hi,
      lo.trans_le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ jt))⟩
  have inj : Set.InjOn f ↑S := by
    rintro ⟨i,p⟩ ha ⟨j,q⟩ hb he
    obtain ⟨_,_,pp,_,_,lp⟩ := good _ ha
    obtain ⟨jp,jt,pq,_,_,_⟩ := good _ hb
    change i*p = j*q at he
    change 9*M < 20*T*p at lp
    have tp : T < p := by
      by_contra! bad
      nlinarith only [lp,hT,Nat.mul_le_mul_left (20*T) bad,sq_nonneg (T:ℤ)]
    have dv : p ∣ j*q := he ▸ dvd_mul_left _ _
    have eq : p = q := (Nat.prime_dvd_prime_iff_eq pp pq).mp
      ((pp.dvd_mul.mp dv).resolve_left fun hd => tp.not_ge ((Nat.le_of_dvd jp hd).trans jt))
    subst q
    rw [Nat.mul_right_cancel pp.pos he]
  refine ⟨S.image f,?_,?_⟩
  · intro n hn
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hn
    obtain ⟨_,_,pp,lo,hi,lp⟩ := good a ha
    exact ⟨lo,hi,a.2,pp,dvd_mul_left _ _,lp⟩
  · have hh := log_add_one_le_harmonic T
    simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,
      Nat.cast_add,Nat.cast_one] at hh
    refine le_trans (mul_le_mul_of_nonneg_left hh (by positivity)) ?_
    rw [card_image_iff.mpr inj,show S = (Icc 1 T).sigma (band M) from rfl,
      card_sigma,Nat.cast_sum,Finset.sum_mul,Finset.mul_sum]
    exact sum_le_sum fun j hj => h M j (mem_Icc.mp hj).1
      ((Nat.mul_le_mul_left N₀ (mem_Icc.mp hj).2).trans hM)

end Erdos287.Scheme11PrimeHoles
