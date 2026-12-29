import Erdos287.Scheme16LongCounts
import Erdos287.Scheme16LongEnergy
import Erdos287.Scheme16LongLine
import Erdos287.Scheme16LongGcd

namespace Erdos287.Scheme16Long
open Finset Scheme15Spectral
noncomputable section
set_option maxHeartbeats 1250000

variable {R H Q D A u l : ℕ} {S : Finset Entry}

def loss (a b H : ℕ) : ℝ := tau (a*b) * (1 + 2*(H:ℝ)*((a.gcd b:ℝ)/a))

theorem total_loss (all : ∀ x ∈ S, Row R H D x) (rp : 0 < R)
    (qp : 0 < Q) (qd : Q ≤ D) (hp : 0 < H) :
    ∑ x ∈ S, loss x.a x.b H ≤
      24 * ((R:ℝ)^2*H^2 + R*H^3)*(1/(Q:ℝ)+1/(H:ℝ)) * (1+Real.log R)^8 := by
  let L := 6*(H:ℝ)^2*(1/(Q:ℝ)+1/(H:ℝ))
  let I := Icc 1 R
  have lp : 0 ≤ L := by unfold L;positivity
  have mp : ∀ x ∈ S, pair x ∈ I ×ˢ I := fun x hx =>
    mem_product.mpr ⟨mem_Icc.mpr ⟨(all x hx).ap,(all x hx).ar⟩,
      mem_Icc.mpr ⟨(all x hx).bp,(all x hx).br⟩⟩
  rw [← sum_fiberwise_of_maps_to mp,sum_product]
  calc
    _ ≤ L * ∑ a ∈ I, ∑ b ∈ I, loss a b H := by
      rw [mul_sum]
      refine sum_le_sum fun a _ => ?_
      rw [mul_sum]
      refine sum_le_sum fun b _ => ?_
      have f : ∀ x ∈ S.filter (fun x => pair x = (a,b)), loss x.a x.b H = loss a b H := by
        intro x hx
        obtain ⟨ha,hb⟩ := Prod.mk.inj (mem_filter.mp hx).2
        rw [ha,hb]
      rw [sum_congr rfl f,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (compatible_count all qp qd hp a b)
        (mul_nonneg (tau_nn _) (by positivity))
    _ ≤ L * ((R:ℝ)^2 * (1+Real.log R)^8 + 2*H*(R*(1+Real.log R)^8)) := by
      apply mul_le_mul_of_nonneg_left _ lp
      have b := add_le_add (linear_sum R rp)
        (mul_le_mul_of_nonneg_left (gcd_sum R rp) (show (0:ℝ) ≤ 2*H by positivity))
      refine le_trans (le_of_eq ?_) b
      simp only [I,loss,mul_add,mul_one,sum_add_distrib,mul_sum]
      congr 1
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro c _
      ring
    _ ≤ _ := by
      unfold L
      have j := Real.log_nonneg (show (1:ℝ) ≤ R by exact_mod_cast rp)
      apply le_of_sub_nonneg
      ring_nf
      positivity

theorem typeI_discrete_L2_norm (P : Packet) (S : Finset Entry) (Z : ℝ)
    (rp : 0 < R) (hp : 0 < H) (qp : 0 < Q) (qd : Q ≤ D) (ap : 0 < A) (lp : 0 < l)
    (all : ∀ x ∈ S, Row R H D x)
    (dom : ∀ w ∈ Icc 1 ⌊P.W⌋₊, ∀ u' ∈ window P.U, ∀ v ∈ window P.V,
      ‖P.b w u' v‖ ≤ Z * ((S.filter (fun x => key A u l x = (w,u',v))).card : ℝ)) :
    normSq P ≤ Z^2 * (24 * ((R:ℝ)^2*H^2 + R*H^3)*(1/(Q:ℝ)+1/(H:ℝ)) * (1+Real.log R)^8) := by
  refine (weighted_energy P S (key A u l) pair Z (fun k => tau (k.2.2/l^2))
    (fun _ => tau_nn _) dom (labels all lp)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine le_trans (sum_le_sum ?_) (total_loss all rp qp qd hp)
  intro x hx
  simp only [key,Nat.mul_div_cancel_left _ (show 0 < l^2 by positivity)]
  exact mul_le_mul_of_nonneg_left (line_count (u:=u) (l:=l) ap all hx) (tau_nn _)

end
end Erdos287.Scheme16Long
