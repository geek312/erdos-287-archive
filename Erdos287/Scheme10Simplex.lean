import Erdos287.Scheme10Tensor
import Erdos287.Scheme8Kernel

/-! Integrate out j marked coordinates before squaring. The outer
coordinates then carry the squared weight. -/
namespace Erdos287.Scheme10Simplex
open MeasureTheory Real Scheme10Tensor Scheme8
noncomputable section

def cut (S x : ℝ) : ℝ := if x ≤ S then 1 else 0
def inner (W : ℝ) (g : ℝ → ℝ) (S : ℝ) (j : ℕ) (x : ℝ) :=
  (fold W g j (cut S) x)^2
def moment (W : ℝ) (g : ℝ → ℝ) (S h : ℝ) (K j : ℕ) :=
  h^(K+j) * fold W (fun y => (g y)^2) (K-j) (inner W g S j) 0
def box (L q h : ℝ) (K j : ℕ) :=
  h^(K+j) * ((L^j)^2 * q^(K-j))

variable {W S h u : ℝ} {g : ℝ → ℝ} {j K : ℕ}

theorem weight_sq (p : Weight W g) : Weight W (fun y => (g y)^2) :=
  ⟨p.cont.pow 2,fun _ _ => sq_nonneg _⟩

private theorem cut_anti (S : ℝ) : Antitone (cut S) := by
  intro x y h
  unfold cut; split_ifs <;> norm_num; linarith

private theorem cut_nn (S x : ℝ) : 0 ≤ cut S x := by unfold cut; split <;> norm_num

private theorem inner_anti (p : Weight W g) (S : ℝ) (j : ℕ) :
    Antitone (inner W g S j) :=
  fun _ _ h => pow_le_pow_left₀ (fold_nonneg p (cut_nn S) j _)
    (fold_anti p (cut_anti S) j h) 2

theorem moment_nonneg (p : Weight W g) (hh : 0 < h) :
    0 ≤ moment W g S h K j :=
  mul_nonneg (by positivity) (fold_nonneg (weight_sq p) (fun x => sq_nonneg _) _ _)

theorem moment_upper (p : Weight W g) (hh : 0 < h) :
    moment W g S h K j ≤ box (mass W g) (mass W (fun y => g y ^ 2)) h K j := by
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hh.le _)
  apply fold_le (weight_sq p) (inner_anti p S j)
  intro x
  apply pow_le_pow_left₀ (fold_nonneg p (cut_nn S) j _)
  simpa using fold_le p (cut_anti S) (a:=1) (by intro x; unfold cut; split <;> norm_num) j x

theorem tail_twenty : exp (-20) ≤ (46/125:ℝ)^20 := by
  have h : exp (-1) ≤ 46/125 := by
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    linarith [Real.exp_one_gt_d9]
  rw [show (-20:ℝ)=((20:ℕ):ℝ)*(-1) by norm_num,exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos _).le h _

set_option maxHeartbeats 800000 in
theorem moment_lower (p : Weight W g) (hw : 1 < W) (hh : 0 < h)
    (hu : 0 ≤ u) (hs : S = (K*u+21)*W) (hj : j ≤ 1)
    (mgf : (∫ y in Set.Icc 0 (W-1), exp (y/W)*(g y)^2) ≤
      mass W (fun y => (g y)^2) * exp u) :
    retention * box (mass W g) (mass W (fun y => g y ^ 2)) h K j ≤
      moment W g S h K j := by
  have hp : 0 < W := by linarith
  have hf : ∀ x ≤ S-W, (mass W g ^ j)^2 ≤ inner W g S j x := by
    intro x hx
    apply pow_le_pow_left₀ (pow_nonneg (mass_nn p) _)
    have ht : x + j*(W-1) ≤ S := by
      have hj' : (j:ℝ) ≤ 1 := by exact_mod_cast hj
      nlinarith
    simpa only [one_mul] using fold_full p (cut_anti S) (a:=1)
      (T:=S) (fun t h => by simp [cut,h]) j x ht
  have ht := fold_tail (weight_sq p) hp (inner_anti p S j) (fun _ => sq_nonneg _)
    (sq_nonneg _) hf mgf (K-j) 0
  have hku : ((K-j:ℕ):ℝ)*u ≤ K*u :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le K j) hu
  have htr : retention ≤ 1 - exp ((0-(S-W))/W+((K-j:ℕ):ℝ)*u) := by
    unfold retention
    apply sub_le_sub_left
    apply le_trans _ tail_twenty
    apply exp_le_exp.mpr
    rw [hs, show (0-((K*u+21)*W-W))/W= -(K*u+20) by field_simp; ring]
    linarith
  unfold moment box
  rw [mul_left_comm, mul_comm retention]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ ht) (by positivity)
  exact mul_le_mul_of_nonneg_left htr
    (mul_nonneg (sq_nonneg _) (pow_nonneg (mass_nn (weight_sq p)) _))

theorem box_identity {L q : ℝ} (hk : 2 ≤ K) :
    box L q h K 0 * box L q h K 2 = box L q h K 1 ^ 2 := by
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hk
  subst K
  simp only [box,show ∀ n : ℕ, 2+n-1=n+1 by intros; omega,
    show ∀ n : ℕ, 2+n-2=n by intros; omega,Nat.sub_zero,pow_add]
  ring

end
end Erdos287.Scheme10Simplex
