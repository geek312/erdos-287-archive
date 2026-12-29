import Erdos287.Scheme15NeighborPrimes

/-! Uniform bounds for both neighbours. A prime power above M/L
leaves room for at most one distinct prime divisor above L. -/
namespace Erdos287.Scheme15Neighbor
open Finset Real Filter
noncomputable section
set_option maxHeartbeats 1600000

variable {p d j M n N : ℕ} {ε : ℝ}

def form (d j : ℕ) (s : Bool) := if s then d*j+1 else d*j-1
def root (d : ℕ) (s : Bool) (p : ℕ) :=
  (((d:ZMod p)⁻¹) * (if s then -1 else 1)).val

def huge (M n : ℕ) : Prop :=
  ∃ q k : ℕ, Nat.Prime q ∧ q^(k+1) ∣ n ∧ (M:ℝ) / limit M < (q^(k+1):ℕ)

theorem class_divides (s : Bool) (hp : p.Prime) (nd : ¬p ∣ d)
    (pp : 0 < form d j s) (h : j ≡ root d s p [MOD p]) : p ∣ form d j s := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have e := (ZMod.natCast_eq_natCast_iff j (root d s p) p).mpr h
  rw [root,ZMod.natCast_zmod_val] at e
  have t : ((d*j:ℕ):ZMod p) = if s then -1 else 1 := by
    rw [Nat.cast_mul,e,← mul_assoc,ZMod.coe_mul_inv_eq_one _
      (hp.coprime_iff_not_dvd.mpr nd).symm,one_mul]
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  cases s with
  | true => simp [form,Nat.cast_add,t] at *
  | false =>
    have pos : 1 ≤ d*j := by simp [form] at pp;omega
    rw [form,if_neg (by decide),Nat.cast_sub pos,t]
    simp

theorem solitary (mn : n ≤ M) (hn : 0 < n) (big : huge M n) :
    ∃ q : ℕ, ∀ p : ℕ, p.Prime → limit M < p → p ∣ n → p = q := by
  obtain ⟨q,k,hq,⟨u,rfl⟩,h⟩ := big
  refine ⟨q,?_⟩
  intro p hp lp dv
  rcases hp.dvd_mul.mp dv with a|a
  · exact (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow a)
  have small := (div_lt_iff₀ (show 0 < limit M from exp_pos _)).mp h
  have u' := Nat.le_of_dvd (Nat.pos_of_mul_pos_left hn) a
  have pl : (u:ℝ) < limit M := by
    apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α:=ℝ) (q^(k+1)))
    exact lt_of_le_of_lt (by exact_mod_cast mn : ((q^(k+1):ℕ):ℝ)*u ≤ M) small
  exact ((lp.trans_le (Nat.cast_le.mpr u')).not_ge pl.le).elim

theorem score_le (s : Bool) (mn : form d j s ≤ M) (hn : 0 < form d j s)
    (big : huge M (form d j s)) :
    score (root d s) ((band M).filter fun p => ¬p ∣ d) j ≤ 1 := by
  obtain ⟨q,hq⟩ := solitary mn hn big
  simp only [score,hits,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  apply Nat.cast_le_one.mpr
  apply card_le_one.mpr
  have f (p : ℕ) (h : p ∈ ((band M).filter fun p => ¬p ∣ d).filter
      (fun p => j ≡ root d s p [MOD p])) : p = q := by
    obtain ⟨h,r⟩ := mem_filter.mp h
    obtain ⟨b,nd⟩ := mem_filter.mp h
    obtain ⟨x,y⟩ := mem_sdiff.mp b
    have pp := (mem_filter.mp x).2
    refine hq p pp ?_ (class_divides s pp nd hn r)
    by_contra! le
    exact y (mem_filter.mpr ⟨mem_Ioc.mpr ⟨pp.pos,Nat.le_floor le⟩,pp⟩)
  exact fun i hi k hk => (f i hi).trans (f k hk).symm

theorem uniform (he : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ (d N : ℕ), 0 < d → d ≤ M → (M:ℝ)^((1:ℝ)/5) ≤ N →
      ∀ (s : Bool) (B : Finset ℕ), B ⊆ range N →
      (∀ j ∈ B, 0 < form d j s ∧ form d j s ≤ M ∧ huge M (form d j s)) →
      (B.card:ℝ) ≤ ε*N := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (band_large (5+8/ε)),
    eventually_gt_atTop (1:ℕ)] with M bandok hm d N dp dm size s B sub bad
  let P := (band M).filter fun p => ¬p ∣ d
  have mx : 1 < (M:ℝ) := by exact_mod_cast hm
  have hi := remove_divisors dp dm mx bandok.2
  have tot : freq ((band M).filter fun p => p ∣ d) + freq P = freq (band M) :=
    sum_filter_add_sum_filter_not _ _ _
  have count : 4+8/ε ≤ freq P := by linarith only [bandok.1,hi,tot]
  have pr (p) (hp : p ∈ P) : Nat.Prime p := (mem_filter.mp
    (mem_sdiff.mp (mem_filter.mp hp).1).1).2
  have sm : (P.card:ℝ)^2 ≤ N := by
    have a : P ⊆ Ioc 0 ⌊(M:ℝ)^((1:ℝ)/10)⌋₊ :=
      fun _ h => (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h).1).1).1
    have b : (P.card:ℝ) ≤ (M:ℝ)^((1:ℝ)/10) :=
      (Nat.cast_le.mpr (by simpa only [Nat.card_Ioc,tsub_zero] using card_le_card a)).trans
        (Nat.floor_le (by positivity))
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) b 2).trans ?_
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
    exact size
  have a := rare (root d s) pr sm (by linarith [show 0 < (8:ℝ)/ε by positivity]) sub
    (fun j h => score_le s (bad j h).2.1 (bad j h).1 (bad j h).2.2)
  apply le_of_mul_le_mul_right _ (show 0 < (8:ℝ)/ε by positivity)
  refine (mul_le_mul_of_nonneg_left (by linarith only [count] : 8/ε ≤ freq P)
    (Nat.cast_nonneg (α:=ℝ) B.card)).trans (a.trans_eq ?_)
  field_simp

end
end Erdos287.Scheme15Neighbor

