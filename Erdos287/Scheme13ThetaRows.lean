import Erdos287.Scheme13Price

/-! Both transforms use the actual truncated divisor coefficients. -/
namespace Erdos287.Scheme13ThetaRows
open Real Finset Erdos287GapTheory.AffineSieve LocalModel
open Scheme9Isolation Scheme11Grouped Scheme12AuxRows Scheme13Price Scheme13BasicRows
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → ℕ} {i j : ι}
  {d e : ι → ℕ} {P T L U x₀ r u : ℕ} {C X R : ℝ}

structure Context (a P T L U x₀ : ℕ) (C X R : ℝ) : Prop where
  grh : GRHPrimeDiscrepancyBound C x₀
  onset : x₀ ≤ a*L
  lp : 0 < a*L
  le : L ≤ U
  xp : 1 ≤ X
  rp : 1 ≤ R
  log : Real.log (((a * (P * (T^2 * ⌊R⌋₊^2)):ℕ):ℝ)*(a*U+1:ℕ)) ≤ 8*X

theorem Context.big {a : ℕ} (c : Context a P T L U x₀ C X R) : 1 ≤ fee C X (a*U+1) :=
  fee_ge c.grh.1 c.xp (Nat.succ_pos _)

theorem Context.price {a q b D : ℕ} (c : Context a P T L U x₀ C X R)
    (hq : q ≤ a*(P*(T^2*⌊R⌋₊^2))) (hb : b < q) (hc : b.Coprime q)
    (hφ : q.totient = a * (P.totient * D)) :
    |(∑ k ∈ (Ioc (a*L) (a*U+1)).filter (fun k => k ≡ b [MOD q]),thetaAt k) -
      spanLen L U / P.totient * (1/(D:ℝ))| ≤ fee C X (a*U+1) := by
  have ap : 0 < a := Nat.pos_of_dvd_of_pos (dvd_mul_right _ _) c.lp
  have al : a ≤ q.totient :=
    Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.zero_lt_of_lt hb)) (by rw [hφ]; exact dvd_mul_right _ _)
  have t := interval c.grh c.onset c.lp c.le hb hc hq c.log c.xp ap al
  rw [hφ,Nat.cast_mul,Nat.cast_mul,mul_comm (a:ℝ) ((P.totient:ℝ)*D),mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr ap.ne')] at t
  simpa only [div_eq_mul_inv,mul_inv,one_mul,mul_assoc,mul_comm,mul_left_comm] using t

theorem pair_row (s : System A P) (c : Context (A i) P T L U x₀ C X R)
    (ne : i ≠ j) (hd : d ∈ marked T P i j) (he : e ∈ marked T P i j)
    (hr : r ∈ Icc 1 ⌊R⌋₊) (hu : u ∈ Icc 1 ⌊R⌋₊) :
    let t := Nat.lcm r u
    |row A d e i j P t L U thetaAt - spanLen L U / P.totient * density d e P t| ≤
      fee C X (A i*U+1) := by
  intro t
  obtain ⟨yes,no⟩ := reduced_row s ne hd he hr hu
  by_cases ok : allowed d e P t
  · obtain ⟨b,hφ,p,hp,hco,eq⟩ := yes ok
    rw [eq,density,if_pos ok]
    simpa only [Nat.cast_mul] using c.price b hp hco hφ
  · rw [no ok,density,if_neg ok,mul_zero,sub_self,abs_zero]
    exact zero_le_one.trans c.big

theorem single_row (s : System A P) (c : Context (A i) P T L U x₀ C X R)
    (hd : d ∈ marked T P i i) (he : e ∈ marked T P i i) :
    |Scheme11Single.row A d e P L U (fun n => thetaAt (form A i n)) -
      spanLen L U / P.totient * primeKernel i d e| ≤ fee C X (A i*U+1) := by
  obtain ⟨d₀,di,_⟩ := mem_filter.mp hd
  obtain ⟨e₀,ei,_⟩ := mem_filter.mp he
  have hi : lcms d e i = 1 := by simp [lcms,di,ei]
  have h := Scheme11Single.single_transform s d₀ e₀ hi
  by_cases hc : compatible (lcms d e)
  · obtain ⟨p,hp,hco,law⟩ := h.1 hc
    have ok : allowed d e P 1 := ⟨hc,by simp,by simp⟩
    have hφ := totient_split s d₀ e₀ ok i
    have spec := modulus_specs (v:=(d,e)) d₀ e₀ hc
    simp only [modulus,mul_one,Nat.totient_one,spec.2.2.2] at hφ
    have r : 1 ≤ ⌊R⌋₊ := (Nat.one_le_floor_iff _).mpr c.rp
    have b := Nat.mul_le_mul_left (A i) (Nat.mul_le_mul_left P (spec.2.1.trans
      (Nat.le_mul_of_pos_right _ (pow_pos (show 0 < ⌊R⌋₊ from r) 2))))
    rw [law L U thetaAt,primeKernel,if_pos ⟨hc,di,ei⟩]
    simpa only [Nat.cast_prod,one_div] using c.price b hp hco hφ
  · rw [h.2 hc,primeKernel,if_neg (fun h => hc h.1),mul_zero,sub_self,abs_zero]
    exact zero_le_one.trans c.big

end
end Erdos287.Scheme13ThetaRows
