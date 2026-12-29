import Erdos287.Scheme13System

/-!
A sharp coefficient envelope. Split d using the totient divisor sum,
and send each pair (r,u), with u dividing d dividing r, to r/u.
Squarefreeness makes this a lossless injection. Thus the bound on
the transformed coefficients costs only one sieve mass per site.
-/
namespace Erdos287.Scheme14FourthMoment
open Finset Erdos287GapTheory.AffineSieve LocalModel
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

theorem atom_bound (P T d : ℕ) :
    (∑ r ∈ (sieveAtoms P T).filter (fun r => d ∣ r), (d:ℝ) / r.totient) ≤
      sieveMass P T := by
  let S := (sieveAtoms P T).filter (fun r => d ∣ r)
  let pairs := S ×ˢ d.divisors
  let cut := fun a : ℕ × ℕ => a.1 / a.2
  have data : ∀ a ∈ pairs, a.2 ∣ d ∧ a.2 * cut a = a.1 ∧
      a.2.Coprime (cut a) ∧ cut a ∈ sieveAtoms P T := by
    rintro ⟨r,u⟩ ha
    obtain ⟨hr,hu⟩ := mem_product.mp ha
    obtain ⟨hr,dv⟩ := mem_filter.mp hr
    obtain ⟨b,sf,copr⟩ := mem_filter.mp hr
    obtain ⟨hpos,hmax⟩ := mem_Icc.mp b
    have ud := (Nat.mem_divisors.mp hu).1
    have ur := ud.trans dv
    have px := Nat.div_dvd_of_dvd ur
    have eq := Nat.mul_div_cancel' ur
    exact ⟨ud,eq,Nat.coprime_of_squarefree_mul (eq.symm ▸ sf : Squarefree (u * (r/u))),
      mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos px hpos,
        (Nat.le_of_dvd hpos px).trans hmax⟩,sf.squarefree_of_dvd px,copr.of_dvd_right px⟩⟩
  have cmp : ∀ a ∈ pairs, ∀ b ∈ pairs, cut a = cut b → a.1 ∣ b.1 := by
    intro a ha b hb eq
    obtain ⟨u,e,c,_⟩ := data a ha
    have v := (data b hb).2.1
    have db := (mem_filter.mp (mem_product.mp hb).1).2
    rw [← e]
    exact c.mul_dvd_of_dvd_of_dvd (u.trans db) (eq.symm ▸ v ▸ dvd_mul_left _ _)
  have inj : Set.InjOn cut pairs := by
    intro a ha b hb eq
    have ab := Nat.dvd_antisymm (cmp a ha b hb eq) (cmp b hb a ha eq.symm)
    apply Prod.ext ab
    have hpos : 0 < cut b := (mem_Icc.mp (mem_filter.mp (data b hb).2.2.2).1).1
    exact Nat.eq_of_mul_eq_mul_right hpos (by
      rw [(data b hb).2.1,← ab,← eq,(data a ha).2.1])
  have sub : pairs.image cut ⊆ sieveAtoms P T := by
    intro r hr
    obtain ⟨a,h,rfl⟩ := mem_image.mp hr
    exact (data a h).2.2.2
  calc
    _ = ∑ a ∈ pairs, (a.2.totient:ℝ)/a.1.totient := by
      rw [sum_product]
      refine sum_congr rfl fun r _ => ?_
      simp only [← sum_div,← Nat.cast_sum,Nat.sum_totient]
    _ = ∑ n ∈ pairs.image cut, (n.totient:ℝ)⁻¹ := by
      rw [sum_image inj]
      apply sum_congr rfl
      intro a ha
      obtain ⟨u,e,c,_⟩ := data a ha
      have hp : 0 < (a.2.totient:ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_dvd_of_pos u
          (Nat.pos_of_ne_zero (Nat.mem_divisors.mp (mem_product.mp ha).2).2))
      have t : a.1.totient = a.2.totient * (cut a).totient :=
        (congrArg Nat.totient e).symm.trans (Nat.totient_mul c)
      rw [t,Nat.cast_mul,div_mul_eq_div_div,div_self hp.ne',one_div]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => by positivity

theorem coeff_sharp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P T : ℕ} {y : (ι → ℕ) → ℝ} {d : ι → ℕ}
    (hy : ∀ r ∈ support T P, |y r| ≤ 1) (hd : d ∈ support T P) :
    |coefficients T P y d| ≤ sieveMass P T ^ Fintype.card ι := by
  let U := fun i => (sieveAtoms P T).filter (fun r => d i ∣ r)
  let D := (support T P).filter (fun r => ∀ i, d i ∣ r i)
  let h := fun i (n : ℕ) => (d i:ℝ)/n.totient
  have sub : D ⊆ Fintype.piFinset U := by
    intro r hr
    obtain ⟨u,v⟩ := mem_filter.mp hr
    refine Fintype.mem_piFinset.mpr fun i => mem_filter.mpr ⟨?_,v i⟩
    have hi := Fintype.mem_piFinset.mp (mem_filter.mp u).1 i
    exact mem_filter.mpr ⟨by simpa using hi, (supported_factors u i).1,
      (mem_filter.mp u).2.2.1.symm.of_dvd_right (dvd_prod_of_mem r (mem_univ i))⟩
  have mu (i : ι) : |((ArithmeticFunction.moebius (d i):ℤ):ℝ)|=1 :=
    by exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree (supported_factors hd i).1
  unfold coefficients
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ r ∈ D, ∏ i, h i (r i) := by
      apply sum_le_sum
      intro r hr
      simp only [abs_mul,Finset.abs_prod,mu,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _),
        one_mul,abs_div,h,prod_div_distrib,Nat.cast_prod]
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_right
        (prod_nonneg fun _ _ => by positivity) (hy r (mem_filter.mp hr).1))
        (prod_nonneg fun _ _ => by positivity)
    _ ≤ ∑ r ∈ Fintype.piFinset U, ∏ i, h i (r i) :=
      sum_le_sum_of_subset_of_nonneg sub fun _ _ _ =>
        prod_nonneg fun _ _ => by dsimp [h]; positivity
    _ = ∏ i, ∑ n ∈ U i, h i n := (prod_univ_sum U h).symm
    _ ≤ ∏ _ : ι, sieveMass P T := prod_le_prod
      (fun _ _ => sum_nonneg fun _ _ => by dsimp [h]; positivity)
      fun i _ => atom_bound P T (d i)
    _ = _ := by simp

end
end Erdos287.Scheme14FourthMoment
