import Erdos287.Scheme13SignedPrincipal
import Erdos287.Scheme13PairModel

namespace Erdos287.Scheme13SignedBound
open Finset Filter Topology Erdos287GapTheory Erdos287GapTheory.AffineSieve LocalModel
open PrimeConditioned Ordinary Maynard.Cube Transfer Scheme10Far Scheme11Grouped Scheme11Projection
open Scheme12Mixture Scheme12Conditioning Scheme12Centered Scheme12AuxModel Scheme12SignedModel
open Scheme12MainUpper Scheme12DoubleBox Scheme13System Scheme13SignedRows Scheme13SignedPrincipal
open scoped Classical
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P X N T W d : ℕ}

theorem larger_fold {u v : (Option ι → ℕ) → ℝ} (hx : X ≤ N)
    (h : ∀ z, 0 ≤ u z ∧ u z ≤ v z) (a : ι → ℕ) :
    0 ≤ dropY X P u a ∧ dropY X P u a ≤ dropY N P v a := by
  refine ⟨sum_nonneg fun z _ => div_nonneg (h z).1 (Nat.cast_nonneg _), ?_⟩
  unfold dropY folded
  apply le_trans (sum_le_sum (g:=fun z => v z / ((z none).totient:ℝ))
    (fun z _ => div_le_div_of_nonneg_right (h z).2 (Nat.cast_nonneg _)))
  exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (support_sub hx))
    (fun z _ _ => div_nonneg ((h z).1.trans (h z).2) (Nat.cast_nonneg _))

theorem larger_diagonal (hx : X ≤ N) (y : (Sites ι → ℕ) → ℝ) (h : ∀ z, 0 ≤ y z) :
    diagonal (eraseTwo X P (pad T P y)) X P ≤ diagonal (eraseTwo N P y) N P := by
  refine (padded_diagonal y h).trans ?_
  unfold diagonal
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (support_sub hx) (fun _ _ _ => by positivity))
  refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
  have v := larger_fold (P:=P) hx (larger_fold (P:=P) hx (fun z => ⟨h z,le_rfl⟩)) z
  exact pow_le_pow_left₀ v.1 v.2 _

theorem mass_compare (P : ℕ) (h : X ≤ N) : sieveMass P X ≤ sieveMass P N := by
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
  refine filter_subset_filter _ ?_
  simp only [Nat.floor_natCast]
  exact Icc_subset_Icc_right h

theorem beyond (hw : W ≠ 0) (p : PrimeIndex X (preMod W (d+1))) : d+1 < p.val := by
  obtain ⟨_,pr,co⟩ := mem_filter.mp p.property
  by_contra! hn
  exact (pr.dvd_iff_not_coprime.mp (prime_dvd_preMod pr hw (Or.inr hn))) co.symm

set_option maxHeartbeats 1400000 in
theorem mixed_upper (hw : W ≠ 0) (hd : 2 ≤ d) (hX : X ≤ N)
    {r : Roots ι X (preMod W (d+1))} (M : Scheme11Pair.Marks r)
    (inj : ∀ p, Function.Injective (r p)) (y : (Sites ι → ℕ) → ℝ)
    (hy : ∀ z, 0 ≤ y z ∧ y z ≤ 1)
    (cap : 3*((Fintype.card ι:ℝ)+1)^2 ≤ d) :
    let P := preMod W (d+1)
    let c := 3*((Fintype.card ι:ℝ)+1)^2
    let G := sieveMass P N
    mixMean M (Scheme12Conditioning.α M) (fun x =>
      Z r (eraseTwo X P (pad T P y)) x ^ 2) ≤
      diagonal (eraseTwo N P y) N P + 2*c/d * G^(Fintype.card ι + 4) := by
  intro P c G
  have hg : 0 ≤ sieveMass P X := sum_nonneg fun _ _ => by positivity
  have hb (z) (_ : z ∈ support X P) : |pad T P y z| ≤ 1 := by
    unfold pad
    split
    · rw [abs_of_nonneg (hy z).1]; exact (hy z).2
    · norm_num
  have bound : ∀ u∈support (ι:=ι) X P, |eraseTwo X P (pad T P y) u| ≤
      1*sieveMass P X*sieveMass P X := by
    intro u _
    exact folded_bound none (mul_nonneg zero_le_one hg)
      (fun v _ => folded_bound none zero_le_one hb (fun o => o.elim 1 v)) _
  have a (p : PrimeIndex X P) : 4 ≤ p.val := (show 4 ≤ d+2 by omega).trans (beyond hw p)
  have m := mixture_tail hw hd M inj _ (fun p => (rate_bounds M p (a p)).2.2)
    (by positivity) bound cap
  apply le_trans (sub_le_iff_le_add'.mp (abs_le.mp m).2) (add_le_add
    (larger_diagonal hX y (fun z => (hy z).1)) ?_)
  have h : sieveMass P X ≤ G := mass_compare P hX
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg h _)
    (show 0 ≤ 2*c/d by unfold c; positivity))
  dsimp only [P,c]
  rw [pow_add]
  exact le_of_eq (by ring)

end
end Erdos287.Scheme13SignedBound
