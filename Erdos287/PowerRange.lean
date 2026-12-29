import Erdos287.PowerSound
import Erdos287.Scheme3EnvelopeAndPrimePowers

/-! An exact power exclusion interval and a conservative rational subinterval
for the integer chain. The endpoints of Span are open on the left. -/
namespace Erdos287.Power
open Erdos287GapTheory Finset

theorem power_excluded {A : Finset ℕ} (h : IsExceptionalSet A)
    {q s c : ℕ} (hq : q.Prime) (hs : 0 < s)
    (cut : A.max' h.nonempty < (c+1)*q^s) (b : B c < q) :
    ∀ n ∈ A, ¬q^s ∣ n := by
  have quot := (Nat.div_lt_iff_lt_mul (pow_pos hq.pos s)).mpr cut
  exact forbiddenPower (U := A.max' h.nonempty) hq hs
    (fun n hn => ⟨by have := h.two_le n hn; omega, A.le_max' n hn⟩)
    (by simpa only [one_div] using h.sum_inv_eq_one)
    ((B_mono (Nat.le_of_lt_succ quot)).trans_lt b)

/-- One large prime and one large prime power force adjacent omissions.
This uses the strict first-denominator inequality, even at the right endpoint. -/
theorem pair_interval {M q s : ℕ} (hq : q.Prime) (hs : 0 < s)
    (large : 2436559 < q) (hp : (6*q^s+1).Prime)
    (lo : 6*q^s+1 ≤ M) (hi : (M:ℝ) ≤ Real.exp 1 * ((6*q^s : ℕ) : ℝ)) :
    ¬ ExceptionalMax M := by
  rintro ⟨A,h,rfl⟩
  have pos : (0:ℝ) < ↑(q^s : ℕ) := by exact_mod_cast pow_pos hq.pos s
  have near := (Scheme3.min_transcendental_sandwich h).2.trans_le hi
  have left : A.min' h.nonempty ≤ 6*q^s := by
    have a := lt_of_mul_lt_mul_left near (Real.exp_pos 1).le
    have a' : (A.min' h.nonempty : ℝ) < ((6*q^s+1 : ℕ) : ℝ) := by
      rw [Nat.cast_add,Nat.cast_one]; linarith
    exact Nat.le_of_lt_succ (by exact_mod_cast a')
  have limit : A.max' h.nonempty < 17*q^s := by
    have hh : (A.max' h.nonempty : ℝ) < ↑(17*q^s : ℕ) := by
      rw [Nat.cast_mul,Nat.cast_ofNat] at hi ⊢
      linarith only [hi,mul_lt_mul_of_pos_right Real.exp_one_lt_d9 pos,pos]
    exact_mod_cast hh
  have b : B 16 = 2436559 := by decide +kernel
  rcases h.gap_le_two (6*q^s) left lo with h0|h1
  · exact power_excluded h hq hs (c:=16) limit (by omega) _ h0 (dvd_mul_left _ _)
  · have b2 : B 2 = 3 := by decide
    have largeP := hp.two_le
    have qq : q ≤ q^s := Nat.le_self_pow hs.ne' q
    exact power_excluded h hp (s:=1) (c:=2) (by decide) (by rw [pow_one];omega)
      (by omega) _ h1 (by rw [pow_one])

def Span (l u : ℕ) := ∀ M, l < M → M ≤ u → ¬ ExceptionalMax M

theorem Row.span (r : Row) (h : r.valid = true) : Span r.z r.stop := by
  simp only [Row.valid,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨big,hs,size⟩,cert⟩,pr⟩ := h
  have hk : ∀ x ∈ ([2] : List ℕ), x.Prime := by simp [Nat.prime_two]
  have hq := certify_sound hk cert
  intro M lo hi
  apply pair_interval hq hs big (orderOK_sound hq hs size pr) lo
  have hm : M*100 ≤ 271*r.z := (Nat.le_div_iff_mul_le (by decide : 0<100)).mp hi
  have hm' : (M:ℝ)*100 ≤ 271*(r.z:ℝ) := by exact_mod_cast hm
  change (M:ℝ) ≤ Real.exp 1 * (r.z:ℝ)
  linarith only [hm',mul_le_mul_of_nonneg_right
    (show (271:ℝ)/100 ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9])
    (Nat.cast_nonneg (α := ℝ) r.z)]

theorem test_sound {l u : ℕ} {rows : List Row} (h : test l u rows = true) : Span l u := by
  induction rows generalizing l with
  | nil =>
    simp only [test,decide_eq_true_eq] at h
    intro M lo hi
    omega
  | cons r rs ih =>
    simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
    intro M lo hi
    by_cases e : M ≤ r.stop
    · exact r.span h.1.1 M (h.1.2.trans_lt lo) e
    · exact ih h.2 M (by omega) hi

theorem bridge {l m u : ℕ} (a : Span l m) (b : Span m u) : Span l u := by
  intro M lo hi
  by_cases e : M ≤ m
  · exact a M lo e
  · exact b M (by omega) hi

end Erdos287.Power
