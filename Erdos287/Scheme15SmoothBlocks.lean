import Erdos287PrimeTheory.Pure47Abel
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Algebra.BigOperators.Associated

/-! Uniform parity and one forbidden prime in intervals.
Consecutive blocks of four contain two parity candidates. -/
namespace Erdos287.Scheme15Smooth
open Finset Filter Real Erdos287PrimeTheory.Pure47
open scoped Classical
noncomputable section

variable {p r : ℕ} {X Z a b : ℝ}

theorem block (hp : p.Prime) (hr : r < 2) (hc : p = 2 → r = 1) (j : ℕ) :
    ∃ n : ℕ, j < n ∧ n ≤ j+4 ∧ n%2=r ∧ ¬ p ∣ n := by
  obtain ⟨n,hn,hn',e⟩ : ∃ n, j < n ∧ n ≤ j+2 ∧ n%2=r := by
    by_cases he : (j+1)%2=r
    · exact ⟨j+1,by omega,by omega,he⟩
    · exact ⟨j+2,by omega,by omega,by omega⟩
  by_cases h : p ∣ n
  · refine ⟨n+2,by omega,by omega,by omega,?_⟩
    intro h'
    have h2 := (Nat.dvd_add_right h).mp h'
    have eq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
    have := hc eq
    rw [eq,Nat.dvd_iff_mod_eq_zero] at h
    omega
  exact ⟨n,hn,by omega,e,h⟩

theorem interval (ha : 0<a) (hab : a<b) (hz : 0<Z) (wide : 16 ≤ (b-a)*Z)
    (hp : p.Prime) (hr : r < 2) (hc : p = 2 → r = 1) :
    ∃ S : Finset ℕ, (b-a)/16*Z ≤ S.card ∧
      ∀ n ∈ S, a*Z<n ∧ (n:ℝ)<b*Z ∧ n%2=r ∧ ¬ p ∣ n := by
  let k := ⌊(b-a)*Z/8⌋₊
  let m := ⌊a*Z⌋₊
  choose f l u par cop using fun i : ℕ => block hp hr hc (m+4*i)
  have inj : Function.Injective f := by
    intro i j h
    have := l i
    have := l j
    have := u i
    have := u j
    omega
  refine ⟨(range k).image f,?_,?_⟩
  · rw [card_image_of_injective _ inj,card_range]
    have low : (b-a)*Z/8 < (k:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [low,wide]
  intro n hn
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
  have h := mem_range.mp hi
  refine ⟨?_,?_,par i,cop i⟩
  · exact (Nat.floor_lt (by positivity)).mp (show m<f i by have := l i; omega)
  · have x : (f i:ℝ) ≤ m + 4*(k:ℝ) := by
      exact_mod_cast (show f i ≤ m + 4*k by have := u i; omega)
    have lo : (m:ℝ) ≤ a*Z := Nat.floor_le (by positivity)
    have hi : (k:ℝ) ≤ (b-a)*Z/8 := Nat.floor_le (by have := sub_pos.mpr hab; positivity)
    linarith only [lo,hi,x,wide]

def band (X : ℝ) (p : ℕ) := (primesBetween X 1 2).erase p

theorem band_mem (hx : 0<X) {q : ℕ} (hq : q ∈ band X p) :
    q.Prime ∧ X < q ∧ (q:ℝ) ≤ X^2 ∧ q ≠ p := by
  obtain ⟨ne,h⟩ := mem_erase.mp hq
  obtain ⟨a,b,r⟩ := (mem_primesBetween hx).mp h
  exact ⟨r,by simpa using a,by norm_cast at b,ne⟩

theorem band_mass :
    ∀ᶠ X : ℝ in atTop, ∀ p : ℕ, 1/4 ≤ ∑ q ∈ band X p, (q:ℝ)⁻¹ := by
  have l : 1/2 < log 2 - log 1 := by rw [log_one]; linarith [log_two_gt_d9]
  have high := (Chen.primeReciprocal_mertens_power_interval
    (a:=1) (b:=2) (by norm_num) (by norm_num)).eventually (lt_mem_nhds l)
  filter_upwards [high,eventually_ge_atTop 4] with X h hx p
  have hx' : 1<X := by linarith
  have s : 1/2 < ∑ q ∈ primesBetween X 1 2, (q:ℝ)⁻¹ := by
    rw [primesBetween,Chen.primeReciprocal_interval_sum_eq (one_lt_rpow hx' (by norm_num))
      (rpow_le_rpow_of_exponent_le hx'.le (by norm_num))]
    exact h
  unfold band
  by_cases hq : p ∈ primesBetween X 1 2
  · rw [← sum_erase_add _ _ hq] at s
    have x := ((mem_primesBetween (zero_lt_one.trans hx')).mp hq).1
    rw [rpow_one] at x
    have y : (p:ℝ)⁻¹ ≤ 1/4 := by
      rw [← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (hx.trans x.le)
    linarith
  rw [erase_eq_of_notMem hq]
  linarith

end
end Erdos287.Scheme15Smooth
