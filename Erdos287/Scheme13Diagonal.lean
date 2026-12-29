import Erdos287.Scheme13Frame

/-! The one-mark diagonal is estimated by a tangent inequality on
each fiber. Only one linear cross term needs the truncation estimate. -/
namespace Erdos287.Scheme13Diagonal
open Finset Erdos287GapTheory.AffineSieve Transfer LocalModel Ordinary PrimeConditioned
open Scheme13Frame Scheme13BoxLaw Scheme13Normalizers Scheme13Truncation Scheme13Collisions
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P : ℕ} {N h W : ℝ}

def rest (m : ι) (u : ι → ℕ) : Remaining m → ℕ := fun i => u i

def invs (m : ι) (u : ι → ℕ) := ∏ i : Remaining m, ((u i).totient:ℝ)⁻¹

theorem ordinary_eq (P : ℕ) (N : ℝ) (v : ℕ → ℝ) :
    diagonal (ι:=ι) (tensor v) (bound N) P =
      Scheme13Retention.joint (ι:=ι) P N (fun _ r => v r ^ 2) := by
  refine sum_congr rfl fun r _ => ?_
  simp only [tensor,div_eq_mul_inv,prod_mul_distrib,prod_pow]

theorem ordinary_bounds (f : Frame (Fintype.card ι) P N h W) :
    let D := diagonal (ι:=ι) (tensor (value N h W)) (bound N) P
    (1-2/1000000) * (second P N h W)^(Fintype.card ι) ≤ D ∧
      D ≤ (second P N h W)^(Fintype.card ι) := by
  dsimp only
  rw [ordinary_eq]
  refine ⟨unmarked f,?_⟩
  have a := Scheme13Retention.joint_upper (P:=P) (ι:=ι)
    (v:=fun _ r => value N h W r ^ 2) (fun _ _ => sq_nonneg _) f.hn
  rw [prod_const,card_univ] at a
  exact a

theorem cross (m : ι) (v : ℕ → ℝ) (P : ℕ) (N : ℝ) :
    (∑ u ∈ projected m (bound N) P, folded m (tensor v) (bound N) P u *
      tensor v (rest m u) * invs m u) = Scheme13Retention.joint P N (marked v m) := by
  have maps (r : ι → ℕ) (hr : r ∈ support (bound N) P) :
      eraseSlot m r ∈ projected m (bound N) P := mem_image_of_mem (eraseSlot m) hr
  unfold Scheme13Retention.joint
  rw [← sum_fiberwise_of_maps_to maps]
  refine sum_congr rfl fun u _ => ?_
  rw [folded,sum_mul,sum_mul]
  refine sum_congr rfl fun r hr => ?_
  have e : rest m u = fun i : Remaining m => r i := by
    funext i
    rw [rest,← (mem_filter.mp hr).2]
    simp [eraseSlot,Function.update_of_ne i.property]
  have z : invs m u = ∏ i : Remaining m, ((r i).totient:ℝ)⁻¹ := by
    rw [invs]
    exact prod_congr rfl fun i _ => congrArg (fun a : ℕ => (a.totient:ℝ)⁻¹) (congrFun e i)
  rw [z,e,tensor,tensor,Fintype.prod_eq_mul_prod_subtype_ne _ m]
  conv_rhs => rw [Fintype.prod_eq_mul_prod_subtype_ne _ m]
  have a (i : Remaining m) : marked v m i (r i) = v (r i)^2 := if_neg i.property
  simp only [a,show marked v m m (r m) = v (r m) from if_pos rfl,div_eq_mul_inv,
    prod_mul_distrib,prod_pow]
  ring

theorem reference (m : ι) (v : ℕ → ℝ) (hn : 1 < N) (P : ℕ) :
    (∑ u ∈ projected m (bound N) P, tensor v (rest m u) ^ 2 * invs m u) ≤
      (total P N (fun r => v r ^ 2))^(Fintype.card ι-1) := by
  have inj : Set.InjOn (rest m) ↑(projected m (bound N) P) := by
    intro u hu u' hu' he
    funext i
    by_cases h : i = m
    · subst i
      exact (projected_unit m hu).trans (projected_unit m hu').symm
    · exact congrFun he ⟨i,h⟩
  let f : (Remaining m → ℕ) → ℝ := fun u => ∏ i, v (u i)^2 / ((u i).totient:ℝ)
  have sub : (projected m (bound N) P).image (rest m) ⊆ atomBox (Remaining m) P N := by
    intro u hu
    obtain ⟨_,hu',rfl⟩ := mem_image.mp hu
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hu'
    refine Fintype.mem_piFinset.mpr fun i => ?_
    change eraseSlot m r i ∈ sieveAtoms P N
    rw [eraseSlot, Function.update_of_ne i.property]
    exact Fintype.mem_piFinset.mp ((supp_mem hn).mp hr).1 i
  have eq : ∑ u ∈ atomBox (Remaining m) P N, f u =
      (total P N (fun r => v r ^ 2))^(Fintype.card ι-1) := by
    unfold f atomBox
    rw [← prod_univ_sum (fun _ : Remaining m => sieveAtoms P N)
      (fun _ r => v r ^ 2 / ((r.totient):ℝ)),prod_const,card_univ,remaining_count]
    rfl
  rw [← eq]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (f:=f)
    (fun i _ _ => prod_nonneg fun j _ => div_nonneg (sq_nonneg _) (by positivity)))
  rw [sum_image inj]
  refine le_of_eq (sum_congr rfl fun u _ => ?_)
  simp only [f, tensor, rest, invs, div_eq_mul_inv, prod_mul_distrib, prod_pow]

theorem tangent (m : ι) (v : ℕ → ℝ) (hn : 1 < N) (P : ℕ) (a : ℝ) :
    2*a*Scheme13Retention.joint P N (marked v m) -
        a^2*(total P N (fun r => v r ^ 2))^(Fintype.card ι-1) ≤
      projectedDiagonal m (tensor v) (bound N) P := by
  refine le_trans (sub_le_sub_left
    (mul_le_mul_of_nonneg_left (reference m v hn P) (sq_nonneg a)) _) ?_
  rw [← cross, mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun u _ => ?_
  change _ ≤ (folded m (tensor v) (bound N) P u)^2 * invs m u
  have nn : 0 ≤ invs m u := prod_nonneg fun i _ => by positivity
  linarith only [mul_nonneg (sq_nonneg (folded m (tensor v) (bound N) P u -
    a*tensor v (rest m u))) nn]

theorem single_bound (f : Frame (Fintype.card ι) P N h W) (m : ι) :
    (1-4/1000000) * (second P N h W ^ (Fintype.card ι-1) * first P N h W ^ 2) ≤
      projectedDiagonal m (tensor (value N h W)) (bound N) P := by
  refine le_trans ?_ (tangent m (value N h W) f.hn P (first P N h W))
  have e := mul_le_mul_of_nonneg_left (with_mark f m)
    (mul_nonneg (show (0:ℝ)≤2 by norm_num) f.first_pos.le)
  unfold second at *
  linarith only [e]

end
end Erdos287.Scheme13Diagonal
