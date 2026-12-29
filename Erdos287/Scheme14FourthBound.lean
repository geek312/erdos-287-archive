import Erdos287.Scheme14FourthRoots

/-! A fourth moment for short divisor sums with an arbitrary finite set
of sites. The affine roots need only be separated on the retained
parameters. In particular the normal presieve works. -/
namespace Erdos287.Scheme14FourthMoment
open Finset Erdos287GapTheory.AffineSieve
open Scheme11Grouped
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

variable {ι : Type*} [Fintype ι] {A : ι → ℕ} {X R B : ℝ} {t : Finset ℕ}
  {D : Finset (ι → ℕ)} {l : (ι → ℕ) → ℝ}

def rows (A : ι → ℕ) (D : Finset (ι → ℕ)) (n : ℕ) : Finset (Fin 4 → ι → ℕ) :=
  Fintype.piFinset fun _ => D.filter (fun d => ∀ i, d i ∣ form A i n)

theorem point_rows (A : ι → ℕ) (hl : ∀ d ∈ D, |l d| ≤ B) (n : ℕ) :
    weight A D l n ^ 2 ≤ B^4 * ((rows A D n).card:ℝ) := by
  let u := D.filter (fun d => ∀ i, d i ∣ form A i n)
  have b : |∑ d ∈ u, l d| ≤ B * (u.card:ℝ) :=
    (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun d (hd : d ∈ u) =>
      hl d (mem_filter.mp hd).1)).trans (by simp [mul_comm]))
  have e : (rows A D n).card = u.card ^ 4 := by
    rw [rows,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin]
  rw [weight,← sum_filter,e,Nat.cast_pow,← mul_pow]
  simpa only [show (4:ℕ)=2*2 by rfl,pow_mul,sq_abs] using
    pow_le_pow_left₀ (abs_nonneg _) b 4

theorem pack (hr : R^4 ≤ X) (hs : ∀ d ∈ D, ((∏ i, d i:ℕ):ℝ) ≤ R)
    {n : ℕ} {d : Fin 4 → ι → ℕ} (hd : d ∈ rows A D n) :
    (∀ j i, d j i ≠ 0) ∧ ((∏ i, freq d i:ℕ):ℝ) ≤ X ∧ ∀ i, freq d i ∣ form A i n := by
  have hx := Fintype.mem_piFinset.mp hd
  have pos : ∀ j i, 0 < d j i := fun j i =>
    Nat.pos_of_dvd_of_pos ((mem_filter.mp (hx j)).2 i) (Nat.succ_pos _)
  refine ⟨fun j i => (pos j i).ne', ?_,fun i =>
    lcm_dvd fun j _ => (mem_filter.mp (hx j)).2 i⟩
  calc
    _ ≤ ((∏ i, ∏ j, d j i:ℕ):ℝ) := by
      norm_cast
      exact prod_le_prod (fun _ _ => Nat.zero_le _)
        fun i _ => Nat.le_of_dvd (prod_pos fun j _ => pos j i) (lcm_dvd_prod _ _)
    _ = ∏ j, ((∏ i, d j i:ℕ):ℝ) := by rw [prod_comm,Nat.cast_prod]
    _ ≤ ∏ _ : Fin 4, R := Finset.prod_le_prod
      (fun j _ => Nat.cast_nonneg _) (fun j _ => hs _ (mem_filter.mp (hx j)).1)
    _ ≤ X := by simpa using hr

theorem root_sum (hc : ∀ n ∈ t, Pairwise fun i j => (form A i n).Coprime (form A j n))
    (hX : 1 ≤ X) (hr : R^4 ≤ X) (hs : ∀ d ∈ D, ((∏ i, d i:ℕ):ℝ) ≤ R)
    (ht : ∀ n ∈ t, (n:ℝ) ≤ X) :
    (∑ n ∈ t, ((rows A D n).card:ℝ)) ≤ 2 * X * (1 + Real.log X)^(15*Fintype.card ι) := by
  let F := t.biUnion (rows A D)
  have data : ∀ d ∈ F, (∀ j i, d j i ≠ 0) ∧ ((∏ i, freq d i:ℕ):ℝ) ≤ X := by
    intro d hd
    obtain ⟨n,_,hn⟩ := mem_biUnion.mp hd
    exact ⟨(pack hr hs hn).1, (pack hr hs hn).2.1⟩
  calc
    _ ≤ ∑ n ∈ t, ∑ d ∈ F, if ∀ i, freq d i ∣ form A i n then (1:ℝ) else 0 := by
      apply sum_le_sum
      intro n hn
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      exact Nat.cast_le.mpr (card_le_card (fun d hd => mem_filter.mpr
        ⟨mem_biUnion.mpr ⟨n,hn,hd⟩,(pack hr hs hd).2.2⟩))
    _ ≤ 2 * X * ∑ d ∈ F, ((∏ i, freq d i:ℕ):ℝ)⁻¹ := by
      rw [sum_comm,mul_sum]
      refine sum_le_sum fun d hd => ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,← div_eq_mul_inv]
      exact root_card _ (fun i => Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr
        (fun j _ => (data d hd).1 j i))) hc ht (data d hd).2
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_reciprocals hX (fun _ hu => (data _ hu).1) (fun _ hu => (data _ hu).2))
      (by positivity)

/-- Any finite support with product at most R. No pointwise
squarefreeness assumption on the entries is needed. -/
theorem fourth_unrestricted
    (hc : ∀ n ∈ t, Pairwise fun i j => (form A i n).Coprime (form A j n))
    (hX : 1 ≤ X) (hr : R^4 ≤ X) (hs : ∀ d ∈ D, ((∏ i, d i:ℕ):ℝ) ≤ R)
    (hl : ∀ d ∈ D, |l d| ≤ B) (ht : ∀ n ∈ t, (n:ℝ) ≤ X) :
    (∑ n ∈ t, (weight A D l n)^2) ≤
      2 * X * B^4 * (1 + Real.log X)^(15*Fintype.card ι) := by
  calc
    _ ≤ B^4 * ∑ n ∈ t, ((rows A D n).card:ℝ) := by
      rw [mul_sum]
      exact sum_le_sum fun n _ => point_rows A hl n
    _ ≤ B^4 * (2 * X * (1 + Real.log X)^(15*Fintype.card ι)) :=
      mul_le_mul_of_nonneg_left (root_sum hc hX hr hs ht) (by positivity)
    _ = _ := by ring

theorem fourth_moment_15K {P : ℕ}
    (hc : ∀ n ∈ t, P ∣ n → Pairwise fun i j => (form A i n).Coprime (form A j n))
    (hX : 1 ≤ X) (hr : R^4 ≤ X) (hs : ∀ d ∈ D, ((∏ i, d i:ℕ):ℝ) ≤ R)
    (hl : ∀ d ∈ D, |l d| ≤ B) (ht : ∀ n ∈ t, (n:ℝ) ≤ X) :
    (∑ n ∈ t, (presieve P n * weight A D l n)^2) ≤
      2 * X * B^4 * (1 + Real.log X)^(15*Fintype.card ι) := by
  have r := fourth_unrestricted (t:=t.filter fun n => P ∣ n)
    (fun n hn => hc n (mem_filter.mp hn).1 (mem_filter.mp hn).2)
    hX hr hs hl (fun n hn => ht n (mem_filter.mp hn).1)
  rw [sum_filter] at r
  refine le_trans (le_of_eq ?_) r
  exact sum_congr rfl fun n _ => by unfold presieve; split <;> simp

end
end Erdos287.Scheme14FourthMoment
