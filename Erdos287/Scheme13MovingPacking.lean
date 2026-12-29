import Erdos287.Scheme13MovingBands
import Erdos287.Scheme13LongerCut

/-! The simultaneous two-weight packing inequality with an independent
scale v. All intervals are open on the left and closed on the right. -/
namespace Erdos287.Scheme13MovingPacking
open Finset Filter Real Scheme9Paths Scheme12Packing Scheme13EntropyTheta Scheme13LongerCut
open private excluded forced_list from Erdos287.Scheme12LongBands
open scoped Classical
noncomputable section

def Slice (M : ℕ) (a b t v : ℝ) (H : Finset ℕ) : Prop :=
  (∀ n ∈ H, a*M < (n:ℝ) ∧ (n:ℝ) ≤ b*M) ∧
  t*(b-a)*M*v ≤ (H.card:ℝ) ∧ safe M H

theorem pack {n M : ℕ} {b : ℕ → ℝ} {t v : ℝ} {H : ℕ → Finset ℕ}
    (hm : 0 < (M:ℝ)) (hr : 0 < v) (ht : 0 < t)
    (hb : StrictMono b) (hb0 : exp (-1) < b 0) (hbn : b n = 1)
    (hgap : exp (-1)*M + 1 ≤ b 0 * M)
    (h1 : t ≤ ∑ i ∈ range n, (b (i+1)-b i) / b (i+1))
    (h2 : (1-2*exp (-1))*t ≤ ∑ i ∈ range n, (b (i+1)-b i)*(1-exp (-1)/b i))
    (hH : ∀ i ∈ range n, Slice M (b i) (b (i+1)) t v (H i)) :
    Loss M (t*t*v) ((range n).biUnion H) := by
  have low (i : ℕ) := hb0.trans_le (hb.monotone (Nat.zero_le i))
  have pos (i : ℕ) := (exp_pos _).trans (low i)
  have dis : (↑(range n) : Set ℕ).PairwiseDisjoint H := by
    intro i hi j hj hij
    apply disjoint_left.mpr
    intro m hmi hmj
    have I := (hH i hi).1 m hmi
    have J := (hH j hj).1 m hmj
    rcases lt_or_gt_of_ne hij with h | h
    · exact (J.1.trans_le (I.2.trans (mul_le_mul_of_nonneg_right (hb.monotone h) hm.le))).false
    · exact (I.1.trans_le (J.2.trans (mul_le_mul_of_nonneg_right (hb.monotone h) hm.le))).false
  refine ⟨?_,?_,?_,?_⟩
  · intro m h
    obtain ⟨i,hi,hm'⟩ := mem_biUnion.mp h
    obtain ⟨l,u⟩ := (hH i hi).1 m hm'
    have up := hb.monotone (show i+1 ≤ n from mem_range.mp hi)
    rw [hbn] at up
    refine ⟨(hgap.trans (mul_le_mul_of_nonneg_right (hb.monotone (Nat.zero_le i)) hm.le)).trans l.le,?_⟩
    exact_mod_cast u.trans (mul_le_of_le_one_left hm.le up)
  · rw [sum_biUnion dis]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 ht.le) hr.le).trans ?_
    rw [mul_sum,sum_mul]
    refine sum_le_sum fun i hi => ?_
    have hp : 0 < b (i+1) * M := mul_pos (pos _) hm
    calc
      _ = t*(b (i+1)-b i)*M*v * (1/(b (i+1)*M)) := by
        have := pos (i+1)
        field_simp
      _ ≤ (H i).card * (1/(b (i+1)*M)) :=
        mul_le_mul_of_nonneg_right (hH i hi).2.1 (by positivity)
      _ = ∑ _m ∈ H i, 1/(b (i+1)*M) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun m h => one_div_le_one_div_of_le
        ((mul_pos (pos i) hm).trans ((hH i hi).1 m h).1) ((hH i hi).1 m h).2
  · rw [sum_biUnion dis]
    have r := mul_le_mul_of_nonneg_right h2
      (show 0 ≤ t*M*v by positivity)
    refine le_trans (le_of_eq (by ring : (1-2*exp (-1))*M*(t*t*v) =
      (1-2*exp (-1))*t*(t*M*v))) (r.trans ?_)
    rw [sum_mul]
    refine sum_le_sum fun i hi => ?_
    have p := pos i
    have c := sub_nonneg.mpr ((div_le_one p).mpr (low i).le)
    calc
      _ = t*(b (i+1)-b i)*M*v * (1-exp (-1)/b i) := by ring
      _ ≤ (H i).card * (1-exp (-1)/b i) := mul_le_mul_of_nonneg_right (hH i hi).2.1 c
      _ = ∑ _m ∈ H i, (1-exp (-1)/b i) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := by
        refine sum_le_sum fun m h => sub_le_sub_left ?_ _
        have lo := ((hH i hi).1 m h).1
        rw [div_le_div_iff₀ ((mul_pos p hm).trans lo) p]
        simpa only [mul_assoc,mul_left_comm,mul_comm] using
          mul_le_mul_of_nonneg_left lo.le (exp_pos (-1)).le
  · intro A ha hmax
    refine disjoint_left.mpr fun m hh hma => ?_
    obtain ⟨i,hi,hmi⟩ := mem_biUnion.mp hh
    exact disjoint_left.mp ((hH i hi).2.2 A ha hmax) hmi hma

theorem excluded_size {M T : ℕ} (ht : (3*T)^2 < M)
    (hc : (entropyList M (3*T)).card^4 ≤ M)
    (hl : log (M:ℝ) ^ 8 ≤ M) :
    ((excluded M T).card:ℝ)*(log M)^2 ≤ M := by
  let c := (entropyList M (3*T)).card
  have hb : (excluded M T).card ≤ c * (3*T) := by
    unfold excluded
    exact card_image_le.trans (by rw [card_product,Nat.card_Icc]; simp [c])
  have hu : ((3*T:ℕ):ℝ)^2 ≤ M := by exact_mod_cast ht.le
  have hv : (c:ℝ)^4 ≤ M := by exact_mod_cast hc
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
  calc
    _ ≤ ((c:ℝ)*((3*T:ℕ):ℝ)*(log M)^2)^4 := by
      have hbr : ((excluded M T).card:ℝ) ≤ (c:ℝ)*((3*T:ℕ):ℝ) := by exact_mod_cast hb
      gcongr
    _ = (c:ℝ)^4 * (((3*T:ℕ):ℝ)^2)^2 * log M ^ 8 := by ring
    _ ≤ (M:ℝ) * (M:ℝ)^2 * M := by gcongr
    _ = (M:ℝ)^4 := by ring

end
end Erdos287.Scheme13MovingPacking
