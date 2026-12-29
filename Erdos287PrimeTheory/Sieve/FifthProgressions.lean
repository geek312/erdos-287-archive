import Erdos287PrimeTheory.Distribution

/-! Prime progression estimates for the reversed fifth-root sieve.
The parity and divisibility identity is from the campaign's RosserPairing. -/

open Finset Filter Erdos287MajorArcs
open scoped Topology Classical
namespace Erdos287PrimeTheory.FifthSieve
noncomputable section

theorem residue {n d : ℕ} (hd : Odd d) :
    Nat.ModEq (4*d) n (2*d-1) ↔ n % 4 = 1 ∧ d ∣ (n+1)/2 := by
  obtain ⟨a,ha⟩ := hd
  have hdpos : 0 < d := by omega
  have hr : 2*d-1 < 4*d := by omega
  change n % (4*d) = (2*d-1) % (4*d) ↔ _
  rw [Nat.mod_eq_of_lt hr]
  constructor
  · intro h
    let j := n / (4*d)
    have hn : n = (2*d-1) + (4*d)*j := by
      have hh := Nat.mod_add_div n (4*d)
      rw [h] at hh
      exact hh.symm
    have h4 : n = 4*(a+d*j)+1 := by
      have hh : 2*d-1=4*a+1 := by omega
      rw [hn,hh]
      ring
    refine ⟨by omega,2*j+1,?_⟩
    have hh : n+1 = 2*(d*(2*j+1)) := by
      have hd2 : 2*d-1+1=2*d := by omega
      rw [hn]
      nlinarith only [hd2]
    omega
  · rintro ⟨hn,t,ht⟩
    have hn1 : n+1=2*(d*t) := by omega
    rcases Nat.even_or_odd t with ⟨k,hk⟩ | ⟨k,hk⟩
    · have bad : n+1=4*(d*k) := by rw [hn1,hk]; ring
      omega
    · have hform : n = 2*d-1+(4*d)*k := by
        have h2 : n+1=2*d+(4*d)*k := by rw [hn1,hk]; ring
        omega
      rw [hform,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]

theorem residue_unit {d : ℕ} (hd : Odd d) : (2*d-1).Coprime (4*d) := by
  obtain ⟨a,ha⟩ := hd
  have h : 1 ≤ 2*d := by omega
  have hc : (2*d-1).Coprime (2*d) := (Nat.coprime_self_sub_left h).mpr (Nat.coprime_one_left _)
  have h2 : (2*d-1).Coprime 2 := hc.of_dvd_right (dvd_mul_right 2 d)
  simpa only [← Nat.mul_assoc] using h2.mul_right hc



def residueClass (b : ℕ) : ℕ :=
  if 4 ∣ b ∧ Odd (b/4) then 2*(b/4)-1 else if b=1 then 0 else 1

theorem class_at {d : ℕ} (h : Odd d) : residueClass (4*d) = 2*d-1 := by
  simp [residueClass,h]

theorem reduced (b : ℕ) (hb : 1 ≤ b) :
    residueClass b < b ∧ (residueClass b).Coprime b := by
  unfold residueClass
  split_ifs with hd he
  · have eq := Nat.div_mul_cancel hd.1
    have ho := hd.2
    obtain ⟨k,hk⟩ := ho
    have hc := residue_unit hd.2
    convert And.intro (show 2*(b/4)-1 < 4*(b/4) by omega) hc using 2 <;> omega
  · subst b; decide
  · exact ⟨by omega,Nat.coprime_one_left _⟩

def block (N : ℕ) := (Ioc N (2*N)).filter Nat.Prime

def mass (N b : ℕ) : ℝ :=
  ∑ p ∈ block N, if p%b=residueClass b then Real.log p else 0

def deviation (N b : ℕ) : ℝ := |mass N b - (N:ℝ)/b.totient|

theorem endpoint_diff (N b : ℕ) :
    mass N b = primeWeight ((2*N:ℕ):ℝ) b (residueClass b) -
      primeWeight (N:ℝ) b (residueClass b) := by
  let f (p : ℕ) : ℝ := if p.Prime then (if p%b=residueClass b then Real.log p else 0) else 0
  have prefix_eq (k : ℕ) : primeWeight (k:ℝ) b (residueClass b) = ∑ p ∈ Ioc 0 k, f p := by
    rw [primeWeight_Ioc,Nat.floor_natCast]
    simp only [Finset.sum_filter,f]
    apply sum_congr rfl
    intro p _
    split_ifs <;> rfl
  have hb : mass N b = ∑ p ∈ Ioc N (2*N), f p := by simp [mass,block,Finset.sum_filter,f]
  rw [prefix_eq,prefix_eq,hb,← Finset.sum_Ioc_consecutive f (Nat.zero_le N) (show N ≤ 2*N by omega)]
  ring

theorem reverse_bv {β η : ℝ} (hβ : 0 < β) (hhalf : β < 1/2) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, (∑ b ∈ Icc 1 ⌊(N:ℝ)^β⌋₊, deviation N b) ≤ η*N/Real.log N := by
  obtain ⟨C,hC,H⟩ := prime_distribution_half β hβ hhalf 2 (by decide)
  obtain ⟨x₀,h₀⟩ := eventually_atTop.mp H
  have hncast := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hlog := Real.tendsto_log_atTop.comp hncast
  filter_upwards [hncast.eventually_ge_atTop x₀,hlog.eventually_ge_atTop (3*C/η),
    eventually_gt_atTop (1:ℕ)] with N hx hl hn
  let Q := ⌊(N:ℝ)^β⌋₊
  let X := 2*(N:ℝ)
  have np : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hN : (N:ℝ) ≤ X := by dsimp [X]; linarith
  have hp := Real.log_pos (show 1 < (N:ℝ) by exact_mod_cast hn)
  have ex := h₀ X (hx.trans hN) residueClass reduced
  have en := h₀ (N:ℝ) hx residueClass reduced
  have sub : Icc 1 Q ⊆ Icc 1 ⌊X^β⌋₊ :=
    Finset.Icc_subset_Icc_right (Nat.floor_mono (Real.rpow_le_rpow np.le hN hβ.le))
  have shr := (sum_le_sum_of_subset_of_nonneg sub (fun b _ _ =>
    abs_nonneg (primeWeight X b (residueClass b)-X/b.totient))).trans ex
  have hbound : C*X/(Real.log X)^2 ≤ C*X/(Real.log N)^2 := by
    apply div_le_div_of_nonneg_left (mul_nonneg hC.le (np.le.trans hN)) (sq_pos_of_pos hp)
    gcongr
  have e (b : ℕ) : deviation N b ≤
      |primeWeight X b (residueClass b)-X/b.totient| +
      |primeWeight N b (residueClass b)-(N:ℝ)/b.totient| := by
    unfold deviation
    rw [endpoint_diff]
    push_cast
    let A := primeWeight X b (residueClass b)-X/b.totient
    let B := primeWeight N b (residueClass b)-(N:ℝ)/b.totient
    calc
      _ = |A-B| := by congr 1; dsimp [A,B,X]; ring
      _ ≤ |A|+|B| := by simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le A 0 B
  have tot := sum_le_sum (s:=Icc 1 Q) (fun b _ => e b)
  rw [Finset.sum_add_distrib] at tot
  apply tot.trans ((add_le_add (shr.trans hbound) en).trans ?_)
  have qual : 3*C ≤ η*Real.log N := by
    simpa only [Function.comp_apply,mul_comm η] using (div_le_iff₀ hη).mp hl
  dsimp [X]
  rw [← add_div, sq,← div_div]
  apply div_le_div_of_nonneg_right _ hp.le
  apply (div_le_iff₀ hp).mpr
  nlinarith only [mul_le_mul_of_nonneg_right qual np.le]

end
end Erdos287PrimeTheory.FifthSieve
