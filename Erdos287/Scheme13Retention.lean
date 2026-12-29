import Erdos287.Scheme13Truncation

namespace Erdos287.Scheme13Retention
open Finset Real Erdos287GapTheory.AffineSieve Transfer
open Scheme12FarCDF Scheme12Relative Scheme13FarPresieve Scheme13Dimensions
open Scheme13BoxLaw Scheme13Tilt Scheme13Normalizers Scheme13Collisions Scheme13Truncation
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {K P d : ℕ} {N h W : ℝ}

theorem good_prob {v : ι → ℕ → ℝ} (hv : ∀ i, Law P N (v i)) (hn : 1 < N)
    (c : Shape (Fintype.card ι) h W) (hd : d = precut (Fintype.card ι))
    (small : ∀ p : ℕ, p.Prime → p≤d+1 → p∣P) (u : ι → ℝ)
    (hu : (∑ i, u i) ≤ (Fintype.card ι:ℝ)*rate W + 1)
    (huv : ∀ i, total P N (fun r => tilted N h W r * v i r) ≤ total P N (v i) * exp (u i)) :
    1-2/1000000 ≤ ∑ r ∈ support (bound N) P, ∏ i, prob P N (v i) (r i) := by
  have k := c.kp
  have hd' : 0 < d := by rw [hd,precut]; positivity
  have q := shared hv hd' small
  have eq : (Fintype.card ι:ℝ)^2/d = 1/1000000 := by
    rw [hd,precut,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    field_simp
  rw [eq] at q
  have z := product_tail hv hn c u hu huv
  let S := atomBox ι P N
  let m := fun r : ι → ℕ => ∏ i, prob P N (v i) (r i)
  have all : (∑ r ∈ S, m r) = 1 := by
    unfold m S atomBox
    rw [← prod_univ_sum (fun _ : ι => sieveAtoms P N) (fun i r => prob P N (v i) r)]
    exact prod_eq_one fun i _ => (hv i).prob_unit
  have good : support (ι:=ι) (bound N) P = S.filter (fun r =>
      Pairwise (fun i j => (r i).Coprime (r j)) ∧ (∏ i,r i) ≤ bound N) := by
    ext r
    rw [supp_mem hn,mem_filter]
  rw [good,sum_filter]
  let bad := fun r : ι → ℕ => ¬Pairwise (fun i j => (r i).Coprime (r j))
  let out := fun r : ι → ℕ => ¬(∏ i,r i) ≤ bound N
  apply le_trans (b:=(∑ r ∈ S, m r) - (∑ r ∈ S, if bad r then m r else 0) -
      (∑ r ∈ S, if out r then m r else 0))
  · rw [all]
    exact le_trans (by unfold τ; norm_num : (1:ℝ)-2/1000000 ≤ 1-1/1000000-τ)
      (sub_le_sub (sub_le_sub_left q _) z)
  · rw [← sum_sub_distrib,← sum_sub_distrib]
    refine sum_le_sum fun r _ => ?_
    have nn : 0 ≤ m r := prod_nonneg fun i _ => (hv i).prob_nn _
    unfold bad out
    unfold m at nn ⊢
    split_ifs <;> first | linarith only [nn] | tauto

def joint (P : ℕ) (N : ℝ) (v : ι → ℕ → ℝ) :=
  ∑ r ∈ support (bound N) P, ∏ i, v i (r i) / ((r i).totient:ℝ)

theorem joint_lower {v : ι → ℕ → ℝ} (hv : ∀ i, Law P N (v i)) (hn : 1 < N)
    (c : Shape (Fintype.card ι) h W)
    (small : ∀ p : ℕ, p.Prime → p≤precut (Fintype.card ι)+1 → p∣P)
    (u : ι → ℝ) (hu : (∑ i, u i) ≤ (Fintype.card ι:ℝ)*rate W + 1)
    (huv : ∀ i, total P N (fun r => tilted N h W r * v i r) ≤ total P N (v i) * exp (u i)) :
    (1-2/1000000) * (∏ i, total P N (v i)) ≤ joint P N v := by
  have z := good_prob hv hn c rfl small u hu huv
  simp only [prob,prod_div_distrib,← sum_div] at z
  unfold joint
  simp only [prod_div_distrib]
  exact (le_div_iff₀ (prod_pos fun i _ => (hv i).pos)).mp z

theorem joint_upper {v : ι → ℕ → ℝ} (hv : ∀ i r, 0 ≤ v i r) (hn : 1 < N) :
    joint P N v ≤ ∏ i, total P N (v i) := by
  unfold total
  rw [prod_univ_sum (fun _ : ι => sieveAtoms P N)
    (fun i r => v i r / (r.totient:ℝ))]
  apply sum_le_sum_of_subset_of_nonneg (fun r hr => (supp_mem hn |>.mp hr).1)
  exact fun _ _ _ => prod_nonneg fun _ _ => div_nonneg (hv _ _) (Nat.cast_nonneg _)

end
end Erdos287.Scheme13Retention
