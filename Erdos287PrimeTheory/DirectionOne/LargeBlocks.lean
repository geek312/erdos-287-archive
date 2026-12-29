import Erdos287PrimeTheory.SwitchedRectangles

/-! Dyadic product blocks with a different prime endpoint in every row. -/
open Finset Filter OAI.LargePrimeGaps
open scoped Classical
namespace Erdos287PrimeTheory.Chen.Large
noncomputable section

def primePrefix {q : ℕ} (K : ℕ) (b : ℕ → ℂ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ range K, b n*χ (n:ZMod q)

def prefixBlock {q : ℕ} (D E : ℕ) (a b : ℕ → ℂ) (t : ℕ → ℕ)
    (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ m ∈ Ico D E, a m*χ (m:ZMod q)*primePrefix (t m) b χ

theorem prefixBlock_eq_triangle {q : ℕ} (D E K : ℕ) (a b : ℕ → ℂ) (t : ℕ → ℕ)
    (ht : ∀ m ∈ Ico D E, a m ≠ 0 → t m ≤ K) (χ : DirichletCharacter ℂ q) :
    prefixBlock D E a b t χ = triangularCharacterSum
      (fun m : Fin E => if D ≤ m.val then a m.val else 0) (fun n : Fin K => b n.val)
      (fun m => t m.val) χ := by
  let F := fun (m n : ℕ) =>
    if n < t m then (if D ≤ m then a m else 0)*b n*χ (m:ZMod q)*χ (n:ZMod q) else 0
  have he : triangularCharacterSum
      (fun m : Fin E => if D ≤ m.val then a m.val else 0) (fun n : Fin K => b n.val)
      (fun m => t m.val) χ = ∑ m ∈ range E, ∑ n ∈ range K, F m n := by
    change (∑ m : Fin E, ∑ n : Fin K, F m.val n.val) = _
    simp_rw [Fin.sum_univ_eq_sum_range]
    exact Fin.sum_univ_eq_sum_range (fun m : ℕ => ∑ n ∈ range K, F m n) E
  have hf : (range E).filter (fun m => D ≤ m) = Ico D E := by ext m; simp; omega
  rw [he,prefixBlock,←hf,sum_filter]
  apply sum_congr rfl
  intro m hm
  by_cases h : D ≤ m
  · rw [if_pos h]
    by_cases ha : a m = 0
    · simp [F,h,ha]
    · have hm' := mem_Ico.mpr ⟨h,mem_range.mp hm⟩
      unfold primePrefix
      have hfilter : (range K).filter (fun n => n < t m) = range (t m) := by
        ext n
        simp only [mem_filter,mem_range]
        exact ⟨And.right,fun h => ⟨h.trans_le (ht m hm' ha),h⟩⟩
      rw [←hfilter,sum_filter,mul_sum]
      apply sum_congr rfl
      intro n _
      by_cases hn : n < t m <;> simp [F,h,hn] <;> ring
  · simp [F,h]

theorem prefixBlock_mean (Q D E K k : ℕ) (a b : ℕ → ℂ) (t : ℕ → ℕ)
    (ht : ∀ m ∈ Ico D E, a m ≠ 0 → t m ≤ K) (hk : K ≤ 2^k)
    (ha : ∀ m, ‖a m‖ ≤ 1) (hb : ∀ n, ‖b n‖ ≤ 1) :
    primitiveCharacterMean Q (fun _ χ => ‖prefixBlock D E a b t χ‖) ≤
      ((k:ℝ)+1)*(sieveBilinearConstant Q E K*Real.sqrt E*Real.sqrt K) := by
  let aw := fun m : Fin E => if D ≤ m.val then a m.val else 0
  let bw := fun n : Fin K => b n.val
  have hau : sequenceSize aw ≤ Real.sqrt E := by
    simpa using sequenceSize_le_of_norm_le aw zero_le_one (fun m => by dsimp [aw]; split_ifs <;> simp [ha])
  have hbu : sequenceSize bw ≤ Real.sqrt K := by
    simpa using sequenceSize_le_of_norm_le bw zero_le_one (fun n => hb _)
  simp_rw [prefixBlock_eq_triangle D E K a b t ht]
  have ht' := triangular_primitive_mean_le Q E K k hk aw bw (fun m => t m.val)
  apply ht'.trans
  have hc := sieveBilinearConstant_nonneg Q E K
  have hC : 0 ≤ ((k:ℝ)+1)*sieveBilinearConstant Q E K := mul_nonneg (by positivity) hc
  calc
    _ ≤ ((k:ℝ)+1)*sieveBilinearConstant Q E K*Real.sqrt E*Real.sqrt K :=
      mul_le_mul (mul_le_mul_of_nonneg_left hau hC) hbu (sequenceSize_nonneg _) (by positivity)
    _ = _ := by ring

def clipped {q : ℕ} (k : ℕ) (a b : ℕ → ℂ) (l u : ℕ → ℕ)
    (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ m ∈ Ico 1 (2^k), a m*χ (m:ZMod q)*(primePrefix (u m) b χ - primePrefix (l m) b χ)

theorem clipped_mean (Q X T k : ℕ) (hk : X+1 ≤ 2^k) (a b : ℕ → ℂ) (l u : ℕ → ℕ)
    (ha : ∀ m, ‖a m‖ ≤ 1) (hb : ∀ n, ‖b n‖ ≤ 1)
    (hrows : ∀ m, a m ≠ 0 → T+1 ≤ m ∧ T < X/m ∧ l m ≤ X/m+1 ∧ u m ≤ X/m+1) :
    primitiveCharacterMean Q (fun _ χ => ‖clipped k a b l u χ‖) ≤
      2*(k:ℝ)*((k:ℝ)+1)*vaughanBilinearBound Q X T := by
  let B := fun (q : ℕ) (χ : DirichletCharacter ℂ q) (j : ℕ) (t : ℕ → ℕ) =>
    prefixBlock (2^j) (2^(j+1)) a b t χ
  let V := ((k:ℝ)+1)*vaughanBilinearBound Q X T
  have Vpos : 0 ≤ V := mul_nonneg (by positivity) (vaughanBilinearBound_nonneg ..)
  have step (j : ℕ) (t : ℕ → ℕ) (ht : ∀ m, a m ≠ 0 → t m ≤ X/m+1) :
      primitiveCharacterMean Q (fun q χ => ‖B (q.val+1) χ j t‖) ≤ V := by
    by_cases hx : ∃ m ∈ Ico (2^j) (2^(j+1)), a m ≠ 0
    · obtain ⟨m,hm,hm0⟩ := hx
      have lr := hrows m hm0
      obtain ⟨hD,hE⟩ := mem_Ico.mp hm
      have dl : 0<2^j := pow_pos (by decide) _
      have du : X/m ≤ X/2^j := Nat.div_le_div_left hD dl
      have raw := prefixBlock_mean Q (2^j) (2^(j+1)) (X/2^j+1) k a b t
        (fun n hn hh => (ht n hh).trans (Nat.add_le_add_right (Nat.div_le_div_left (mem_Ico.mp hn).1 dl) 1))
        ((Nat.add_le_add_right (Nat.div_le_self ..) 1).trans hk) ha hb
      exact raw.trans (mul_le_mul_of_nonneg_left
        (vaughan_active_bilinear_bound Q X T j (lr.1.trans_lt hE) (lr.2.1.trans_le du)) (by positivity))
    · push_neg at hx
      have hz (q) (χ : DirichletCharacter ℂ q) : B q χ j t = 0 := by
        apply sum_eq_zero
        intro m hm
        simp [hx m hm]
      simpa [hz,primitiveCharacterMean] using Vpos
  have decomp (q) (χ : DirichletCharacter ℂ q) :
      clipped k a b l u χ = ∑ j ∈ range k, (B q χ j u - B q χ j l) := by
    rw [clipped,sum_Ico_one_pow_two]
    apply sum_congr rfl
    intro j _
    simp only [B,prefixBlock,mul_sub,sum_sub_distrib]
  have h := primitiveCharacterMean_mono (Q:=Q)
    (f:=fun _ χ => ‖clipped k a b l u χ‖)
    (g:=fun q χ => ∑ j ∈ range k, (‖B (q.val+1) χ j u‖ + ‖B (q.val+1) χ j l‖))
    (fun q χ => by rw [decomp]; exact (norm_sum_le ..).trans (sum_le_sum fun j _ => norm_sub_le ..))
  rw [primitiveCharacterMean_sum] at h
  apply h.trans
  calc
    _ ≤ ∑ _j ∈ range k, (V+V) := by
      apply sum_le_sum
      intro j _
      rw [primitiveCharacterMean_add]
      exact add_le_add (step j u (fun m hm => (hrows m hm).2.2.2))
        (step j l (fun m hm => (hrows m hm).2.2.1))
    _ = _ := by simp [V]; ring

end
end Erdos287PrimeTheory.Chen.Large
