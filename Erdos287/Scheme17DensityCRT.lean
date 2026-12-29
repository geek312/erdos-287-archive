import Erdos287.Scheme15Variance
import Erdos287.Scheme16DivHarmonic

/-! Generalized CRT, compatibility of short residues, and complete periods. -/
namespace Erdos287.Scheme17Density
open Finset Real Filter ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta Classical
noncomputable section
set_option maxHeartbeats 950000


variable {a b d e n m X L : ℕ}

theorem totient_lcm_gcd (d e : ℕ) :
    (d.lcm e).totient * (d.gcd e).totient = d.totient * e.totient := by
  let f : ArithmeticFunction ℕ := ⟨Nat.totient,Nat.totient_zero⟩
  have hf : f.IsMultiplicative := ⟨Nat.totient_one,fun h => Nat.totient_mul h⟩
  exact hf.lcm_apply_mul_gcd_apply (x:=d) (y:=e)

theorem short_compatibility (ha : a.Coprime d) (hm : m.Coprime e)
    (ht : a*n ≡ b*m [MOD d.gcd e]) :
    a ≡ b [MOD d.gcd e] ↔ n ≡ m [MOD d.gcd e] := by
  constructor
  · intro h
    exact Nat.ModEq.cancel_left_of_coprime
      (Nat.Coprime.of_dvd_left (Nat.gcd_dvd_left d e) ha.symm)
      (ht.trans (h.symm.mul_right m))
  · intro h
    exact Nat.ModEq.cancel_right_of_coprime
      (Nat.Coprime.of_dvd_left (Nat.gcd_dvd_right d e) hm.symm)
      ((h.symm.mul_left a).trans ht)

def joint (X a d b e : ℕ) : ℝ :=
  ∑ m ∈ range X, if m ≡ a [MOD d] ∧ m ≡ b [MOD e] then 1 else 0

def density (a d b e : ℕ) : ℝ :=
  if a ≡ b [MOD d.gcd e] then 1/(d.lcm e:ℝ) else 0

theorem joint_crt (h : a ≡ b [MOD d.gcd e]) :
    ∃ k : ℕ, ∀ X, joint X a d b e =
      (((range X).filter fun i => i ≡ k [MOD d.lcm e]).card:ℝ) := by
  obtain ⟨k,u,v⟩ := Nat.chineseRemainder' h
  refine ⟨k,fun X => ?_⟩
  have iff (i : ℕ) : (i ≡ a [MOD d] ∧ i ≡ b [MOD e]) ↔ i ≡ k [MOD d.lcm e] :=
    ⟨fun t => Nat.mod_lcm (t.1.trans u.symm) (t.2.trans v.symm),
     fun t => ⟨(t.of_dvd (Nat.dvd_lcm_left _ _)).trans u,
       (t.of_dvd (Nat.dvd_lcm_right _ _)).trans v⟩⟩
  simp only [joint,iff,sum_boole]

theorem joint_empty (h : ¬ a ≡ b [MOD d.gcd e]) : joint X a d b e = 0 := by
  apply sum_eq_zero
  intro i _
  exact if_neg (fun t => h (((t.1.of_dvd (Nat.gcd_dvd_left d e)).symm).trans
    (t.2.of_dvd (Nat.gcd_dvd_right d e))))

theorem joint_period (hd : 0 < d) (he : 0 < e) (hl : d.lcm e ∣ L) :
    joint L a d b e = L * density a d b e := by
  unfold density
  split
  next h =>
    obtain ⟨k,hk⟩ := joint_crt h
    have hp := Nat.lcm_pos hd he
    rw [hk, ← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ hp,
      Nat.mod_eq_zero_of_dvd hl, if_neg (Nat.not_lt_zero _), add_zero,
      Nat.cast_div hl (by positivity),mul_one_div]
  next h => rw [joint_empty h,mul_zero]

theorem joint_round (hd : 0 < d) (he : 0 < e) :
    |joint X a d b e - X * density a d b e| ≤ 1 := by
  unfold density
  split
  next h =>
    obtain ⟨k,hk⟩ := joint_crt h
    rw [hk]
    obtain ⟨h1,h2⟩ := Scheme15Neighbor.class_count (N:=X) (Nat.lcm_pos hd he) k
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  next h => simp [joint_empty h]

theorem actual_period (hd : 0 < d) (he : 0 < e) (ha : a.Coprime d) (hm : m.Coprime e)
    (ht : a*n ≡ b*m [MOD d.gcd e]) :
    joint (d.lcm e) a d b e = if n ≡ m [MOD d.gcd e] then 1 else 0 := by
  rw [joint_period hd he (dvd_refl _),density]
  simp only [← short_compatibility ha hm ht]
  have hp : (0:ℝ) < d.lcm e := by exact_mod_cast Nat.lcm_pos hd he
  split <;> simp [hp.ne']

end
end Erdos287.Scheme17Density

