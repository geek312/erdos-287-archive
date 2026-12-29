import Erdos287.Scheme9PropagationPaths
import Erdos287.Scheme10MaynardMass

/-! Reciprocal subset sums: a single smooth/large-prime split. Prime
powers of small primes are absorbed by cubing the small lcm. -/
namespace Erdos287.Scheme11Entropy
open Finset Real Chebyshev Erdos287GapTheory Scheme9Paths Filter
open scoped Classical
noncomputable section

def reciprocals (S : Finset ℕ) := ∑ i ∈ S, (1:ℚ)/i
def distinctSubsetSums (t : ℕ) := (Icc 1 t).powerset.image reciprocals
def cutoff (t : ℕ) := ⌊(t : ℝ)/log t⌋₊
def large (t a : ℕ) := (t/a).primesLE.filter (fun p => cutoff t < p)
def rough (t : ℕ) := (Icc 1 ⌊log t⌋₊).biUnion fun a =>
  (large t a).image (fun p => p*a)

variable {t a p n : ℕ}

private theorem square_cut (ht : 1 < t) (hp : cutoff t < p) : t < p^2 := by
  have tp : 0 < (t:ℝ) := by positivity
  have lt := log_pos (by exact_mod_cast ht : 1 < (t:ℝ))
  have sq := Real.sqrt_pos_of_pos tp
  have root : log t ≤ √(t:ℝ) := by
    have u := Real.log_le_sub_one_of_pos (show 0 < √(t:ℝ)/2 by positivity)
    rw [Real.log_div sq.ne' (by norm_num), Real.log_sqrt tp.le] at u
    linarith [Real.log_two_lt_d9]
  have sm : √(t:ℝ) ≤ (t:ℝ)/log t := by
    rw [le_div_iff₀ lt]
    exact (mul_le_mul_of_nonneg_left root sq.le).trans (Real.mul_self_sqrt tp.le).le
  have pp : √(t:ℝ) < (p:ℝ) := sm.trans_lt (lt_of_not_ge (fun h => hp.not_ge (Nat.le_floor h)))
  exact_mod_cast (Real.sqrt_lt (by positivity : 0 ≤ (t:ℝ)) (by positivity : 0 ≤ (p:ℝ))).mp pp

theorem smooth_dvd (ht : 1 < t) (hn : n ∈ Icc 1 t) (h : n ∉ rough t) :
    n ∣ (Nat.lcmUpto (cutoff t))^3 := by
  obtain ⟨pos,top⟩ := mem_Icc.mp hn
  apply (Nat.factorization_le_iff_dvd (by omega) (pow_ne_zero 3 (Nat.lcmUpto_ne_zero _))).mp
  intro p
  by_cases pr : p.Prime
  · by_cases div : p ∣ n
    · have small : p ≤ cutoff t := by
        by_contra! hp
        obtain ⟨m,rfl⟩ := div
        have hm : 0 < m := Nat.pos_of_mul_pos_left pos
        have ll := log_pos (by exact_mod_cast ht : 1 < (t:ℝ))
        have wp : (t:ℝ) < p*log t :=
          (div_lt_iff₀ ll).mp (lt_of_not_ge fun h => hp.not_ge (Nat.le_floor h))
        have mlo : (m:ℝ) < log t := by
          have posp : 0 < (p:ℝ) := by exact_mod_cast pr.pos
          exact lt_of_mul_lt_mul_left ((show (p:ℝ)*m ≤ t by exact_mod_cast top).trans_lt wp) posp.le
        exact h (mem_biUnion.mpr ⟨m,mem_Icc.mpr ⟨hm,Nat.le_floor mlo.le⟩,
          mem_image.mpr ⟨p,mem_filter.mpr ⟨Nat.mem_primesLE.mpr
            ⟨(Nat.le_div_iff_mul_le hm).mpr top,pr⟩,hp⟩,rfl⟩⟩)
      have one : 1 ≤ Nat.log p (cutoff t) := Nat.le_log_of_pow_le pr.one_lt (by simpa)
      have hp : p^(n.factorization p / 2) ≤ cutoff t := by
        by_contra! hu
        have sq := square_cut ht hu
        rw [← pow_mul] at sq
        have hi : p^(n.factorization p / 2 * 2) ≤ p^(n.factorization p) :=
          Nat.pow_le_pow_right pr.pos (by omega)
        have bd : p^(n.factorization p) ≤ n := Nat.le_of_dvd pos (Nat.ordProj_dvd n p)
        exact sq.not_ge (hi.trans (bd.trans top))
      have half := Nat.le_log_of_pow_le pr.one_lt hp
      rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,Nat.factorization_lcmUpto _ pr]
      omega
    · rw [Nat.factorization_eq_zero_of_not_dvd div]; exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ pr]; exact Nat.zero_le _

private theorem large_count (ht : 1 < t) (ha : 1 ≤ a) :
    ((large t a).card:ℝ) ≤ (4*t/log t)*(a:ℝ)⁻¹ := by
  have ll := log_pos (by exact_mod_cast ht : 1 < (t:ℝ))
  have pos : 0 < (a:ℝ) := by positivity
  have bound : ((large t a).card:ℝ)*log t ≤ 4*((t:ℝ)/a) := by
    calc
      _ = ∑ _ ∈ large t a, log t := by simp
      _ ≤ ∑ p ∈ large t a, 2*log p := by
        apply sum_le_sum
        intro p hp
        have h := square_cut ht (mem_filter.mp hp).2
        have g := log_le_log (by positivity : 0 < (t:ℝ)) (by exact_mod_cast h.le : (t:ℝ) ≤ p^2)
        simpa using g
      _ ≤ 2*Chebyshev.theta (t/a : ℕ) := by
        rw [theta_eq_sum_primesLE_log,← mul_sum]
        exact mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => log_natCast_nonneg i))
          (by norm_num)
      _ ≤ 4*((t:ℝ)/a) := by
        have h := theta_le_log4_mul_x (Nat.cast_nonneg (α:=ℝ) (t/a))
        have h4 : log 4 ≤ 2 := by
          rw [show (4:ℝ)=2^2 by norm_num,log_pow]; norm_num; linarith [log_two_lt_d9]
        have u : ((t/a:ℕ):ℝ) ≤ (t:ℝ)/a :=
          (le_div_iff₀ pos).mpr (by exact_mod_cast Nat.div_mul_le_self t a)
        linarith [mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg (α:=ℝ) (t/a))]
  rw [show 4*(t:ℝ)/log t*(a:ℝ)⁻¹=4*((t:ℝ)/a)/log t by ring]
  exact (le_div_iff₀ ll).mpr bound

theorem rough_count (ht : 1 < t) (hlog : 1 ≤ log t) :
    ((rough t).card:ℝ) ≤ 4*t/log t * (1+log (log t)) := by
  have lo : 0 < ⌊log t⌋₊ := Nat.floor_pos.mpr hlog
  calc
    _ ≤ ∑ a ∈ Icc 1 ⌊log t⌋₊, ((large t a).card:ℝ) := by
      rw [← Nat.cast_sum]
      exact Nat.cast_le.mpr (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le))
    _ ≤ ∑ a ∈ Icc 1 ⌊log t⌋₊, 4*t/log t * (a:ℝ)⁻¹ :=
      sum_le_sum fun _ ha => large_count ht (mem_Icc.mp ha).1
    _ ≤ _ := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by have : 0 < log t := by linarith
                                            positivity)
      have h := harmonic_le_one_add_log ⌊log t⌋₊
      rw [harmonic_eq_sum_Icc] at h
      push_cast at h
      exact h.trans (add_le_add_right (log_le_log (by positivity) (Nat.floor_le (by linarith))) _)


private theorem rational_grid {S : Finset ℕ} {D : ℕ} (pos : 0 < D)
    (sub : S ⊆ Icc 1 t) (div : ∀ x ∈ S, x ∣ D) :
    ∃ a ≤ t*D, reciprocals S = (a:ℚ)/D := by
  refine ⟨∑ x ∈ S, D/x,?_,?_⟩
  · calc
      _ ≤ ∑ _x ∈ S, D := sum_le_sum fun x _ => Nat.div_le_self _ _
      _ ≤ t*D := by
        rw [sum_const,smul_eq_mul]
        exact Nat.mul_le_mul_right _ ((card_le_card sub).trans (by simp))
  · rw [eq_div_iff (by exact_mod_cast pos.ne' : (D:ℚ) ≠ 0),mul_comm]
    unfold reciprocals
    rw [mul_sum,Nat.cast_sum]
    refine sum_congr rfl fun x hx => ?_
    have hp : 0 < x := (mem_Icc.mp (sub hx)).1
    rw [Nat.cast_div (div x hx) (by exact_mod_cast hp.ne'),mul_one_div]

theorem cardinal_split (ht : 1 < t) :
    (distinctSubsetSums t).card ≤ ((t+1)*4^(3*cutoff t))*2^(rough t).card := by
  let D := (Nat.lcmUpto (cutoff t))^3
  let J := range (t*D+1) ×ˢ (rough t).powerset
  have sub : distinctSubsetSums t ⊆ J.image (fun u => (u.1:ℚ)/D + reciprocals u.2) := by
    intro x hx
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hx
    have h := mem_powerset.mp hS
    obtain ⟨a,ha,e⟩ := rational_grid (D:=D) (pow_pos (Nat.lcmUpto_pos _) _)
      ((sdiff_subset : S \ rough t ⊆ S).trans h)
      (fun n hn => smooth_dvd ht (h (mem_sdiff.mp hn).1) (mem_sdiff.mp hn).2)
    refine mem_image.mpr ⟨(a,S ∩ rough t),mem_product.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le ha),mem_powerset.mpr inter_subset_right⟩,?_⟩
    change (a:ℚ)/D + reciprocals (S ∩ rough t) = reciprocals S
    rw [← e]
    unfold reciprocals
    rw [← sum_union (Disjoint.mono_right inter_subset_right sdiff_disjoint),sdiff_union_inter]
  have top : D ≤ 4^(3*cutoff t) := by
    rw [mul_comm,pow_mul]
    exact Nat.pow_le_pow_left (lcmUpto_le_four_pow _) _
  apply (card_le_card sub).trans
  apply card_image_le.trans
  rw [show J = range (t*D+1) ×ˢ (rough t).powerset from rfl,card_product,card_range,card_powerset]
  apply Nat.mul_le_mul_right
  rw [add_mul,one_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ top) (Nat.one_le_pow _ _ (by decide))

theorem entropyList_card_bound (M t : ℕ) :
    (entropyList M t).card ≤ (distinctSubsetSums t).card * (3*t) := by
  let g := fun r : ℚ => r.num.natAbs.primeFactors
  have sub : entropyList M t ⊆ (distinctSubsetSums t).biUnion g := by
    intro p hp
    obtain ⟨S,hS,hp⟩ := mem_biUnion.mp hp
    exact mem_biUnion.mpr ⟨reciprocals S,mem_image.mpr ⟨S,(mem_erase.mp hS).2,rfl⟩,
      (mem_filter.mp hp).1⟩
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  rw [← smul_eq_mul,← sum_const]
  refine sum_le_sum fun r hr => ?_
  obtain ⟨S,hS,rfl⟩ := mem_image.mp hr
  obtain ⟨a,ha,e⟩ := rational_grid (Nat.lcmUpto_pos t) (mem_powerset.mp hS)
    (fun x hx => Finset.dvd_lcm (f:=id) (mem_powerset.mp hS hx))
  unfold g
  rw [e]
  by_cases ap : a = 0
  · simp [ap]
  have dv : ((a:ℚ)/t.lcmUpto).num.natAbs ∣ a := by
    have d := Int.natAbs_dvd_natAbs.mpr
      (Rat.num_dvd (a:ℤ) (by exact_mod_cast (Nat.lcmUpto_ne_zero t) : (t.lcmUpto:ℤ) ≠ 0))
    simpa only [Rat.divInt_eq_div,Int.cast_natCast,Int.natAbs_natCast] using d
  let q := ((a:ℚ)/t.lcmUpto).num.natAbs
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    _ = ∏ _p ∈ q.primeFactors, 2 := by simp [q]
    _ ≤ ∏ p ∈ q.primeFactors, p := prod_le_prod' fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ a := Nat.le_of_dvd (Nat.pos_of_ne_zero ap) ((Nat.prod_primeFactors_dvd q).trans dv)
    _ ≤ t * 4^t := ha.trans (Nat.mul_le_mul_left _ (lcmUpto_le_four_pow _))
    _ ≤ 2^t * 4^t := Nat.mul_le_mul_right _ (Nat.lt_two_pow_self).le
    _ = 2^(3*t) := by rw [← mul_pow,pow_mul]; rfl


/-- Natural logarithms. This finite bound uses no prime asymptotics. -/
theorem entropy_bound (ht : 1 < t) (hl : 1 ≤ log t) (hu : 1 ≤ log (log t)) :
    log ((distinctSubsetSums t).card:ℝ) ≤ 16 * t * log (log t) / log t := by
  have tp : 0 < (t:ℝ) := by positivity
  have ll : 0 < log t := by linarith
  have raw := rough_count ht hl
  have hp : 0 < ((distinctSubsetSums t).card:ℝ) := by
    exact_mod_cast (card_pos.mpr ⟨reciprocals ∅,mem_image.mpr
      ⟨∅,mem_powerset.mpr (empty_subset _),rfl⟩⟩ : 0 < (distinctSubsetSums t).card)
  have h := log_le_log hp (Nat.cast_le.mpr (cardinal_split ht) : ((distinctSubsetSums t).card:ℝ) ≤ _)
  push_cast at h
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,Nat.cast_mul,Nat.cast_ofNat] at h
  have small : (cutoff t:ℝ) ≤ t/log t := Nat.floor_le (by positivity)
  have h4 : log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow]; norm_num; linarith [log_two_lt_d9]
  have root : log t ≤ √(t:ℝ) := by
    have sq := sqrt_pos_of_pos tp
    have u := log_le_sub_one_of_pos (show 0 < √(t:ℝ)/2 by positivity)
    rw [log_div sq.ne' (by norm_num),log_sqrt tp.le] at u
    linarith [log_two_lt_d9]
  have lb : log t ≤ t/log t :=
    (le_div_iff₀ ll).mpr ((mul_self_le_mul_self ll.le root).trans (mul_self_sqrt tp.le).le)
  have lc : log ((t:ℝ)+1) ≤ 2*((t:ℝ)/log t) := by
    have z := log_le_log (by positivity : (0:ℝ)<t+1)
      (show (t:ℝ)+1 ≤ 2*t by linarith [show 1 ≤ (t:ℝ) by exact_mod_cast ht.le])
    rw [log_mul (by norm_num) tp.ne'] at z
    linarith [log_two_lt_d9]
  have mul : (t:ℝ)/log t ≤ (t:ℝ)/log t * log (log t) :=
    le_mul_of_one_le_right (by positivity) hu
  have z₁ := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α:=ℝ) (cutoff t))
  have z₂ := mul_le_mul_of_nonneg_left (show log 2 ≤ 1 by linarith [log_two_lt_d9])
    (Nat.cast_nonneg (α:=ℝ) (rough t).card)
  simp only [div_eq_mul_inv] at raw small lc mul ⊢
  linarith only [h,raw,small,lc,mul,z₁,z₂]

theorem one_iteration :
    ∀ᶠ t : ℕ in atTop,
      log ((distinctSubsetSums t).card:ℝ) ≤ 16 * t * log (log t) / log t := by
  have h : Tendsto (fun t : ℕ => log t) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 1,h.eventually_ge_atTop 1,
    (tendsto_log_atTop.comp h).eventually_ge_atTop 1] with t ht hl hu
  exact entropy_bound ht hl hu

theorem entropyList_log :
    ∀ᶠ t : ℕ in atTop, ∀ M : ℕ,
      log ((entropyList M t).card:ℝ) ≤ 20 * t * log (log t) / log t := by
  have h : Tendsto (fun t : ℕ => log t) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [one_iteration,eventually_gt_atTop 1,h.eventually_ge_atTop 1,
    (tendsto_log_atTop.comp h).eventually_ge_atTop 1] with t en ht hl hu
  intro M
  change 1 ≤ log (log t) at hu
  have ll : 0 < log t := by linarith
  have lu : 0 < log (log t) := by linarith
  by_cases hs : (entropyList M t).card = 0
  · rw [hs,Nat.cast_zero,log_zero]; positivity
  have pos : (0:ℝ) < (entropyList M t).card := by exact_mod_cast Nat.pos_of_ne_zero hs
  have hcard := log_le_log pos (Nat.cast_le.mpr (entropyList_card_bound M t) :
    ((entropyList M t).card:ℝ) ≤ _)
  have hp : 0 < ((distinctSubsetSums t).card:ℝ) := by
    exact_mod_cast (card_pos.mpr ⟨reciprocals ∅,mem_image.mpr
      ⟨∅,mem_powerset.mpr (empty_subset _),rfl⟩⟩ : 0 < (distinctSubsetSums t).card)
  push_cast at hcard
  rw [log_mul hp.ne' (by positivity),log_mul (by norm_num) (by positivity)] at hcard
  have tp : 0 < (t:ℝ) := by positivity
  have root : log t ≤ √(t:ℝ) := by
    have sq := sqrt_pos_of_pos tp
    have u := log_le_sub_one_of_pos (show 0 < √(t:ℝ)/2 by positivity)
    rw [log_div sq.ne' (by norm_num),log_sqrt tp.le] at u
    linarith [log_two_lt_d9]
  have lb : log t ≤ t/log t :=
    (le_div_iff₀ ll).mpr ((mul_self_le_mul_self ll.le root).trans (mul_self_sqrt tp.le).le)
  have mul : (t:ℝ)/log t ≤ (t:ℝ)/log t * log (log t) :=
    le_mul_of_one_le_right (by positivity) hu
  simp only [div_eq_mul_inv] at lb mul en ⊢
  linarith only [hl,lb,mul,en,hcard,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]

end
end Erdos287.Scheme11Entropy
