import Erdos287.Scheme13Triangle
import Erdos287.Scheme13SignedLimit

/-! Failure of a single balanced factorization of the actual sum of the packets.
The three primes can be chosen at each fixed presieve for all large N. -/
namespace Erdos287.Scheme13RosserTriangle
open Chen.LinearSieve Scheme9 Scheme10Far Scheme12WellFactorableCollapse
open Scheme12ContractedRosser Scheme13Triangle Scheme13Packets
open Scheme13Mertens Scheme13SignedLimit Scheme13Limits
open Filter Finset Erdos287GapTheory Erdos287GapTheory.AffineSieve LocalModel
open scoped Classical
noncomputable section

variable {R : RosserCut} {K p q r P N : ℕ} {b : ℝ}

def whole (R : RosserCut) (K : ℕ) : ArithmeticFunction ℝ :=
  ⟨aggregate R K,by
    rw [recover,coeff_retain,show rosserCoefficient R.P R.z true R.D 0 = 0 from
      Classical.byContradiction fun h => (lt_irrefl 0) (support (R:=R) (t:=0) h).1,zero_mul]⟩

theorem whole_at (R : RosserCut) (K n : ℕ) :
    whole R K n = raw R n * multiplier K n := by
  change aggregate R K n = _
  rw [recover,coeff_retain,raw]

theorem empty (P : Finset ℕ) (z : ℕ) (up : Bool) (D : ℝ)
    (h : ¬ (up = false ∧ D ≤ (z:ℝ)^2)) : [] ∈ rosserTerms P z up D := by
  rw [rosserTerms,if_neg h]
  exact List.mem_cons_self

theorem put {S : Finset ℕ} {z : ℕ} {up : Bool} {D : ℝ} {ps : List ℕ}
    (h : ¬ (up = false ∧ D ≤ (z:ℝ)^2)) (hp : p ∈ S) (hz : p < z)
    (hps : ps ∈ rosserTerms S p (!up) (D / p)) :
    p :: ps ∈ rosserTerms S z up D := by
  rw [rosserTerms,if_neg h]
  refine List.mem_cons.mpr (.inr (List.mem_flatMap.mpr ⟨⟨p,hz⟩,by simp,?_⟩))
  rw [if_pos hp]
  exact List.mem_map.mpr ⟨ps,hps,rfl⟩

def Site (R : RosserCut) (p : ℕ) : Prop :=
  p ∈ R.P ∧ p < R.z ∧ (p:ℝ)^3 < R.D

theorem Site.prime (s : Site R p) : p.Prime := R.prime _ s.1

theorem Site.continueAt (s : Site R p) :
    ¬ ((!true) = false ∧ R.D / p ≤ (p:ℝ)^2) := by
  have h : (0:ℝ) < p := by exact_mod_cast s.prime.pos
  rintro ⟨_,e⟩
  exact s.2.2.not_ge (by rw [pow_succ]; exact (div_le_iff₀ h).mp e)

theorem first (R : RosserCut) (K : ℕ) : whole R K 1 = 1 := by
  have v : raw R 1 = 1 := by
    simpa [raw] using rosserCoefficient_eq_term R.P R.prime R.z true R.D
      (empty _ _ _ _ (by simp))
  rw [whole_at,v]
  simp [multiplier]

theorem single (s : Site R p) (K : ℕ) : whole R K p = -multiplier K p := by
  have v : raw R p = -1 := by
    simpa [raw] using rosserCoefficient_eq_term R.P R.prime R.z true R.D
      (put (by simp) s.1 s.2.1 (empty _ _ _ _ s.continueAt))
  rw [whole_at,v,neg_one_mul]

theorem double (s : Site R p) (u : Site R q) (lt : p < q) (K : ℕ) :
    whole R K (p*q) = multiplier K p * multiplier K q := by
  have v : raw R (p*q) = 1 := by
    have v := rosserCoefficient_eq_term R.P R.prime R.z true R.D
      (put (by simp) u.1 u.2.1
        (put u.continueAt s.1 lt (empty _ _ _ _ (by simp))))
    simpa [raw,Nat.mul_comm q p] using v
  rw [whole_at,v,one_mul,multiplier_mul _ s.prime.ne_zero u.prime.ne_zero]

theorem sign (s : Site R p) (u : Site R q) (lt : p < q) (K : ℕ) :
    whole R K p * whole R K q < 2 * whole R K 1 * whole R K (p*q) := by
  rw [single s,single u,first,double s u lt]
  linarith [mul_pos (multiplier_bounds K p).1 (multiplier_bounds K q).1]

theorem obstruction (s : Site R p) (u : Site R q) (v : Site R r)
    (pq : p < q) (qr : q < r) (big : R.D < (p:ℝ)^4) (K : ℕ)
    (bound : ArithmeticFunction ℝ → Prop) :
    ¬ Split (Real.sqrt R.D) (Real.sqrt R.D) (whole R K) bound := by
  have pos : 0 ≤ R.D := le_trans zero_le_one R.level.le
  have le : (p:ℝ)^2 ≤ (p:ℝ)*q := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast pq.le) (by positivity)
  have h : Real.sqrt R.D < (p:ℝ)^2 :=
    (Real.sqrt_lt pos (sq_nonneg _)).mpr (by rw [← pow_mul]; exact big)
  exact cannot_split s.prime u.prime v.prime pq qr (h.trans_le le)
    (sign s u pq K) (sign u v qr K) (sign s v (pq.trans qr) K) bound

theorem edge_cube {b : ℝ} {N : ℕ} (h : 2 ≤ level b N) :
    (edge b N : ℝ)^3 ≤ level b N ∧ level b N < ((edge b N : ℝ)+1)^3 := by
  have pos : 0 ≤ level b N := le_trans (by norm_num) h
  let x := level b N ^ (3:ℝ)⁻¹
  have he : x^3 = level b N := by
    simpa only [Nat.cast_ofNat] using
      Real.rpow_inv_natCast_pow (n:=3) pos (by decide)
  have xp : 0 ≤ x := Real.rpow_nonneg pos _
  constructor
  · exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le xp) 3).trans_eq he
  · exact he.symm.trans_lt (pow_lt_pow_left₀ (Nat.lt_floor_add_one x) xp (by decide : 3 ≠ 0))

theorem at_upper (h : 2 ≤ level b N) (hp : p.Prime)
    (pp : 0 < P) (lt : P < p) (small : p < edge b N) :
    Site (upperCut P N b) p := by
  have cop : P.Coprime p :=
    (hp.coprime_iff_not_dvd.mpr fun dv => lt.not_ge (Nat.le_of_dvd pp dv)).symm
  refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,small.le⟩,hp,cop⟩, Nat.lt_succ_of_lt small,?_⟩
  rw [upperCut_level h]
  have t : (p:ℝ) < edge b N := by exact_mod_cast small
  exact lt_of_lt_of_le (pow_lt_pow_left₀ t (by positivity) (by decide)) (edge_cube h).1

set_option maxHeartbeats 1000000 in
theorem upper_triple (pp : 0 < P) (h : 2 ≤ level b N)
    (width : 16 * (4096+P) ≤ edge b N) :
    ∃ p q r, Site (upperCut P N b) p ∧ Site (upperCut P N b) q ∧
      Site (upperCut P N b) r ∧ p < q ∧ q < r ∧ (upperCut P N b).D < (p:ℝ)^4 := by
  let m := edge b N / 16
  have h₁ : 4096+P ≤ m := (Nat.le_div_iff_mul_le (by decide : 0 < 16)).mpr (by rwa [Nat.mul_comm])
  have m₀ : 0 < m := lt_of_lt_of_le (by positivity) h₁
  obtain ⟨p,hp,lp,up⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  obtain ⟨q,hq,lq,uq⟩ := Nat.exists_prime_lt_and_le_two_mul (2*m) (by omega)
  obtain ⟨r,hr,lr,ur⟩ := Nat.exists_prime_lt_and_le_two_mul (4*m) (by omega)
  have h₂ : 16*m ≤ edge b N := Nat.mul_div_le _ _
  have h₃ : edge b N+1 ≤ 16*p := by
    rw [Nat.mul_comm 16 p]; exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 16)).mp lp
  refine ⟨p,q,r,at_upper h hp pp (by omega) (by omega),at_upper h hq pp (by omega)
    (by omega),at_upper h hr pp (by omega) (by omega),by omega,by omega,?_⟩
  rw [upperCut_level h]
  have u : (edge b N:ℝ)+1 ≤ 16*(p:ℝ) := by exact_mod_cast h₃
  have l : (4096:ℝ) < p := by exact_mod_cast (show 4096 < p by omega)
  calc
    level b N < ((edge b N:ℝ)+1)^3 := (edge_cube h).2
    _ ≤ (16*(p:ℝ))^3 := pow_le_pow_left₀ (by positivity) u _
    _ = 4096 * (p:ℝ)^3 := by ring
    _ < (p:ℝ)^4 := by rw [show (p:ℝ)^4 = p*(p:ℝ)^3 by ring]; exact mul_lt_mul_of_pos_right l (by positivity)

theorem no_balanced_split (pp : 0 < P) (hb : 0 < b) :
    ∀ᶠ N in atTop, ∀ (K : ℕ) (bound : ArithmeticFunction ℝ → Prop),
      ¬ Split (Real.sqrt (level b N)) (Real.sqrt (level b N)) (whole (upperCut P N b) K) bound := by
  filter_upwards [(level_top hb).eventually_ge_atTop 2,
    (edge_top hb).eventually_ge_atTop (16*(4096+P))] with N h w K bound
  obtain ⟨p,q,r,s,u,v,pq,qr,big⟩ := upper_triple pp h w
  simpa only [upperCut_level h] using obstruction s u v pq qr big K bound

theorem contracted_failures (pp : 0 < P) (hb : 0 < b) :
    ∀ᶠ N in atTop, ∀ K : ℕ,
      ¬ WellFactorable (level b N) (whole (upperCut P N b) K) ∧
      ¬ Admissible (level b N) (whole (upperCut P N b) K) := by
  filter_upwards [no_balanced_split pp hb,(level_top hb).eventually_ge_atTop 1] with N e hn K
  have ge := Real.one_le_sqrt.mpr hn
  have eq := Real.mul_self_sqrt (zero_le_one.trans hn)
  exact ⟨fun w => e K OneBounded (w _ _ ge ge eq),
    fun a => e K DivisorBounded (a.2 _ _ ge ge eq)⟩

theorem fixed_transfer (W : ℕ) (F : ℕ → ℕ → Prop)
    (h : ∀ P, 0 < P → ∀ᶠ N in atTop, F P N) :
    ∀ᶠ x in stages, F (sieve W x) x.2 := by
  apply at_fixed
  intro d
  exact h (sieve W (d,0)) (sieve_pos W (d,0))

def Fails (b : ℝ) (P N : ℕ) : Prop :=
  ∀ K : ℕ, ¬ WellFactorable (level b N) (whole (upperCut P N b) K) ∧
    ¬ Admissible (level b N) (whole (upperCut P N b) K)

/-- At the ordered limit the whole contracted polynomial fails both tests. -/
theorem contracted_polynomial_not_well_factorable (W : ℕ) (hb : 0 < b) :
    ∀ᶠ x in stages, Fails b (sieve W x) x.2 :=
  fixed_transfer W (Fails b) (fun _ pp => contracted_failures pp hb)

end
end Erdos287.Scheme13RosserTriangle
