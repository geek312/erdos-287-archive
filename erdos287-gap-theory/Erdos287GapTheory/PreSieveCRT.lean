import Erdos287GapTheory.AffineProgressions
import Erdos287GapTheory.GrowingCap

namespace Erdos287GapTheory.AffineSieve
open Finset Constellation

theorem slope_difference {v u W : ℕ} (hv : 0 < v) (hvu : v < u)
    (hd : u-v ∣ v) (vw : v ∣ W) (uw : u ∣ W) :
    Nat.lcm v u = (v/(u-v))*((v/(u-v))+1)*(u-v) ∧
    W/v-W/u = W/(Nat.lcm v u) ∧ (W/v-W/u) ∣ W := by
  let h := u-v
  let a := v/h
  have hh : 0<h := by dsimp [h]; omega
  have ha : 0<a := Nat.div_pos (Nat.le_of_dvd hv hd) hh
  have ev : a*h=v := Nat.div_mul_cancel hd
  have eu : (a+1)*h=u := by rw [Nat.add_mul,one_mul,ev]; dsimp [h]; omega
  have hc : Nat.Coprime a (a+1) := by simp
  have el : Nat.lcm v u = a*(a+1)*h := by
    calc
      _ = Nat.lcm (a*h) ((a+1)*h) := by rw [ev,eu]
      _ = _ := by rw [Nat.lcm_mul_right,hc.lcm_eq_mul]
  have dl := Nat.lcm_dvd vw uw
  let t := W/(Nat.lcm v u)
  have et : t*(a*(a+1)*h)=W := el ▸ Nat.div_mul_cancel dl
  have l : W/v=t*(a+1) := by
    apply Nat.eq_of_mul_eq_mul_right hv
    rw [Nat.div_mul_cancel vw,← ev,← et]; ring
  have r : W/u=t*a := by
    apply Nat.eq_of_mul_eq_mul_right (lt_trans hv hvu)
    rw [Nat.div_mul_cancel uw,← eu,← et]; ring
  have e : W/v-W/u=t := by rw [l,r,Nat.mul_add_one,Nat.add_sub_cancel_left]
  exact ⟨el,e,e ▸ ⟨_,et.symm⟩⟩

def preMod (W D : ℕ) := (∏ p ∈ W.primeFactors, p) * primorial D
noncomputable def smallCut (N : ℝ) := ⌊Real.log (Real.log N)/10⌋₊

theorem prime_dvd_preMod {p W D : ℕ} (hp : p.Prime) (hW : W ≠ 0)
    (h : p ∣ W ∨ p ≤ D) : p ∣ preMod W D := by
  rcases h with h|h
  · exact (Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp,h,hW⟩)).trans (dvd_mul_right _ _)
  · have : p ∣ primorial D := Finset.dvd_prod_of_mem id
        (s := (range (D+1)).filter Nat.Prime) (mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩)
    exact this.trans (dvd_mul_left _ _)

theorem preMod_bound {N : ℝ} {W : ℕ} (hw : 0<W) (hN : 1 ≤ Real.log N)
    (hW : (W:ℝ) ≤ (Real.log N)^4) :
    (preMod W (smallCut N):ℝ) ≤ W*(Real.log N)^(1/5:ℝ) ∧
      (preMod W (smallCut N):ℝ) ≤ (Real.log N)^(21/5:ℝ) := by
  let D := smallCut N
  have hd : (D:ℝ) ≤ Real.log (Real.log N)/10 := Nat.floor_le (div_nonneg (Real.log_nonneg hN) (by norm_num))
  have hl : 0 < Real.log N := by linarith
  have hf : (4:ℝ) ≤ Real.exp 2 := by
    rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
    nlinarith [Real.exp_one_gt_d9, Real.exp_pos 1]
  have hp : (primorial D:ℝ) ≤ (Real.log N)^(1/5:ℝ) := calc
    _ ≤ (4:ℝ)^D := by exact_mod_cast primorial_le_four_pow D
    _ ≤ (Real.exp 2)^D := pow_le_pow_left₀ (by norm_num) hf _
    _ = Real.exp ((D:ℝ)*2) := (Real.exp_nat_mul _ _).symm
    _ ≤ _ := by rw [Real.rpow_def_of_pos hl]; apply Real.exp_le_exp.mpr; linarith
  have hr : ((∏ p ∈ W.primeFactors, p : ℕ):ℝ) ≤ W := by
    exact_mod_cast Nat.le_of_dvd hw (Nat.prod_primeFactors_dvd W)
  have hfirst : (preMod W D:ℝ) ≤ W*(Real.log N)^(1/5:ℝ) := by
    unfold preMod; push_cast; exact mul_le_mul (by simpa using hr) hp (by positivity) (by positivity)
  refine ⟨hfirst,hfirst.trans ?_⟩
  calc
    _ ≤ (Real.log N)^4*(Real.log N)^(1/5:ℝ) := mul_le_mul_of_nonneg_right hW (by positivity)
    _ = _ := by rw [← Real.rpow_natCast,← Real.rpow_add hl]; norm_num

theorem preMod_omega {N : ℝ} {W : ℕ} (hw : 0<W) (hN : 64 ≤ Real.log N)
    (hW : (W:ℝ) ≤ (Real.log N)^4) :
    (preMod W (smallCut N)).primeFactors.card ≤ 5*Nat.log 2 ⌊Real.log N⌋₊ := by
  let P := preMod W (smallCut N)
  let m := Nat.log 2 ⌊Real.log N⌋₊
  have hP : 0<P := Nat.mul_pos (prod_pos fun p hp => Nat.pos_of_mem_primeFactors hp) (primorial_pos _)
  have bound := (preMod_bound hw (by linarith) hW).2
  have hm : 6 ≤ m := Nat.le_log_of_pow_le (by decide) (Nat.le_floor (by norm_num; linarith))
  have ht : Real.log N ≤ (2:ℝ)^(m+1) := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1<2) ⌊Real.log N⌋₊
    have hh : (⌊Real.log N⌋₊:ℝ)+1 ≤ (2:ℝ)^(m+1) := by exact_mod_cast h
    exact (Nat.lt_floor_add_one _).le.trans hh
  have hu : (P:ℝ) ≤ (2:ℝ)^(5*m) := calc
    _ ≤ _ := bound
    _ ≤ ((2:ℝ)^(m+1))^(21/5:ℝ) := Real.rpow_le_rpow (by linarith) ht (by norm_num)
    _ = (2:ℝ)^(((m+1:ℕ):ℝ)*(21/5:ℝ)) := by rw [Real.rpow_mul (by norm_num),Real.rpow_natCast]
    _ ≤ _ := by
      rw [← Real.rpow_natCast (2:ℝ) (5*m)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      have : 6 ≤ (m:ℝ) := by exact_mod_cast hm
      linarith
  have h2 : 2^P.primeFactors.card ≤ P := calc
    _ = ∏ _p ∈ P.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ P.primeFactors, p := prod_le_prod' (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    _ ≤ P := Nat.le_of_dvd hP (Nat.prod_primeFactors_dvd P)
  have hpow := h2.trans (by exact_mod_cast hu : P ≤ 2^(5*m))
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hpow

theorem constellation_moduli {q : ℕ → ℕ} {k W : ℕ} (hW : lcmSet (D q k) ∣ W)
    (m : D q k → ℕ) (n : ℕ) (hn : ∀ i : D q k, m i ∣ (W/i.val)*n+1) :
    Pairwise fun i j => (m i).Coprime (m j) := by
  intro i j hij
  have ne : i.val ≠ j.val := fun h => hij (Subtype.ext h)
  have aux (x y : D q k) (h : x.val < y.val) : (m x).Coprime (m y) := by
    obtain ⟨du,dv⟩ := difference_divides q k x.val x.property y.val y.property h
    exact ((pairwise_coprime_values ((member_dvd x.property).trans hW)
      ((member_dvd y.property).trans hW) h du dv n).of_dvd_left (hn x)).of_dvd_right (hn y)
  rcases lt_or_gt_of_ne ne with h | h
  · exact aux i j h
  · exact (aux j i h).symm

theorem presieved_crt {ι : Type*} [Fintype ι] (A m : ι → ℕ) {P : ℕ}
    (h : P.Coprime (∏ i, m i)) (hA : ∀ i, (A i).Coprime (m i))
    (hm : Pairwise fun i j => (m i).Coprime (m j)) :
    ∃ z : ZMod (P*∏ i, m i), ∀ n : ℕ,
      (P ∣ n ∧ ∀ i, m i ∣ form A i n) ↔ (n : ZMod (P*∏ i, m i))=z := by
  obtain ⟨r,hr⟩ := affine_crt A m hA hm
  let E := ZMod.chineseRemainder h
  refine ⟨E.symm (0,r), fun n => ?_⟩
  rw [hr,← ZMod.natCast_eq_zero_iff,← E.injective.eq_iff,E.apply_symm_apply,map_natCast]
  constructor
  · rintro ⟨h₁,h₂⟩
    exact Prod.ext h₁ h₂
  · intro hn
    exact ⟨congrArg Prod.fst hn,congrArg Prod.snd hn⟩

/-- For the actual constellation and premodulus, the product-coprime support
supplies every local slope inverse needed for the single progression. -/
theorem tree_preMod_crt {q : ℕ → ℕ} {k W D₀ : ℕ} (hw : 0<W)
    (hd : lcmSet (D q k) ∣ W) (m : D q k → ℕ)
    (hc : (∏ i, m i).Coprime (preMod W D₀))
    (hm : Pairwise fun i j => (m i).Coprime (m j)) :
    ∃ z : ZMod (preMod W D₀ * ∏ i, m i), ∀ n : ℕ,
      (preMod W D₀ ∣ n ∧ ∀ i : D q k, m i ∣ (W/i.val)*n+1) ↔
        (n : ZMod (preMod W D₀ * ∏ i, m i))=z := by
  apply presieved_crt (fun i : D q k => W/i.val) m hc.symm _ hm
  intro i
  have hiw := (member_dvd i.property).trans hd
  apply Nat.coprime_of_dvd
  intro p hp hA hmi
  have hpW := hA.trans (Nat.div_dvd_of_dvd hiw)
  have hpm := hmi.trans (Finset.dvd_prod_of_mem m (mem_univ i))
  exact (Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpm (prime_dvd_preMod hp hw.ne' (Or.inl hpW))) hc

end Erdos287GapTheory.AffineSieve
