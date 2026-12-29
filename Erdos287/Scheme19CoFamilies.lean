import Erdos287.Scheme19CoNumerator
namespace Erdos287.Scheme19Row
open Finset Real Filter Scheme4 Scheme14Cycles Scheme15Pin Scheme18Global
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000


def smallWords (B r : ℕ) := (Icc 1 B).powerset.filter (fun S => S.card ≤ r)

theorem small_words_card (B r : ℕ) : (smallWords B r).card ≤ (B+1)^r := by
  induction r with
  | zero =>
    have sub : smallWords B 0 ⊆ {∅} := by
      intro T h
      exact mem_singleton.mpr (card_eq_zero.mp (Nat.eq_zero_of_le_zero (mem_filter.mp h).2))
    simpa using card_le_card sub
  | succ r ih =>
    let f := fun x : ℕ × Finset ℕ => if x.1 = 0 then x.2 else insert x.1 x.2
    have sub : smallWords B (r+1) ⊆ ((range (B+1)) ×ˢ (smallWords B r)).image f := by
      intro T ht
      obtain ⟨s,c⟩ := mem_filter.mp ht
      have st := mem_powerset.mp s
      by_cases b : T.card ≤ r
      · refine mem_image.mpr ⟨(0,T),mem_product.mpr ⟨mem_range.mpr (Nat.succ_pos _),
          mem_filter.mpr ⟨s,b⟩⟩,?_⟩
        simp [f]
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < T.card by omega)
      obtain ⟨xl,xu⟩ := mem_Icc.mp (st hx)
      have k := card_erase_add_one hx
      exact mem_image.mpr ⟨(x,T.erase x),mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le xu),
        mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset x T).trans st),by dsimp;omega⟩⟩,
        by simp [f,show x ≠ 0 by omega,insert_erase hx]⟩
    apply (card_le_card sub).trans
    apply card_image_le.trans
    rw [card_product,card_range,pow_succ']
    exact Nat.mul_le_mul_left _ ih

def dualFactors (M l b : ℕ) (T : Finset ℕ) :=
  highDivisors M (cofactorNumerator b (Icc l b ∩ T)) ∪
  highDivisors M (cofactorNumerator b (Icc l b \ T))

/-- One exception set for all interval endpoints, both supports and all rows. -/
def coExceptions (M B r : ℕ) :=
  (Icc 1 B).biUnion fun l => (Icc 1 B).biUnion fun b =>
    (smallWords B r).biUnion (dualFactors M l b)

theorem co_union_estimate {ι : Type*} {M : ℕ} {c : ℝ} (m : 0 < M)
    (T : Finset ι) (f : ι → Finset ℕ)
    (cap : ∀ i ∈ T, ((f i).card:ℝ)*log M ≤ c) :
    ((T.biUnion f).card:ℝ)*log M ≤ T.card * c := by
  have p := log_nonneg (show 1 ≤ (M:ℝ) by exact_mod_cast m)
  apply le_trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_biUnion_le (s:=T) (t:=f))) p)
  rw [Nat.cast_sum,sum_mul,←nsmul_eq_mul,←sum_const]
  exact sum_le_sum cap

theorem co_exception_count {M : ℕ} (m : 0 < M) (B r : ℕ) :
    ((coExceptions M B r).card:ℝ)*log M ≤ 12*(B:ℝ)^3*((B:ℝ)+1)^r := by
  let I := Icc 1 B
  have e : I.card = B := by simp [I,Nat.card_Icc]
  have h (l : ℕ) (hl : l ∈ I) (b : ℕ) (hb : b ∈ I) (T : Finset ℕ) :
      ((dualFactors M l b T).card:ℝ)*log M ≤ 12*B := by
    have sub : Icc l b ⊆ Icc 1 b := Icc_subset_Icc (mem_Icc.mp hl).1 le_rfl
    have p := log_nonneg (show 1 ≤ (M:ℝ) by exact_mod_cast m)
    unfold dualFactors
    apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_union_le _ _)) p)
    rw [Nat.cast_add,add_mul]
    apply (add_le_add (row_prime_count m ((inter_subset_left (s₂:=T)).trans sub))
      (row_prime_count m ((sdiff_subset (t:=T)).trans sub))).trans
    linarith [show (b:ℝ) ≤ B by exact_mod_cast (mem_Icc.mp hb).2]
  apply le_trans (b:=(I.card:ℝ)*(I.card*((smallWords B r).card*(12*(B:ℝ)))))
  · exact co_union_estimate m I _ (fun l hl => co_union_estimate m I _ fun b hb =>
      co_union_estimate m (smallWords B r) _ fun T _ => h l hl b hb T)
  rw [e]
  have y : ((smallWords B r).card:ℝ) ≤ ((B:ℝ)+1)^r := by exact_mod_cast small_words_card B r
  convert mul_le_mul_of_nonneg_left y (by positivity : (0:ℝ) ≤ 12*(B:ℝ)^3) using 1
  ring

end
end Erdos287.Scheme19Row
