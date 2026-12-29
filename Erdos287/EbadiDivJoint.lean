import Erdos287.EbadiDivExtract

/-! Recombination of all squarefree smooth divisors in the unitary operator. -/
namespace Erdos287.EbadiDiv
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
noncomputable section
set_option maxHeartbeats 1300000


open scoped Pointwise

variable {U S : ℝ} {a b e f : ℕ}

theorem split_sum (co : a.Coprime b) (g : ℕ → ℝ) :
    ∑ d ∈ (a*b).divisors, g d = ∑ f ∈ b.divisors, ∑ e ∈ a.divisors, g (e*f) := by
  rw [Nat.divisors_mul,← sum_product' _ _ (fun f e => g (e*f))]
  symm
  refine sum_bij (fun z _ => z.2*z.1) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨f,e⟩ z
    obtain ⟨hf,he⟩ := mem_product.mp z
    exact mem_mul.mpr ⟨_,he,_,hf,rfl⟩
  · rintro ⟨f,e⟩ z ⟨k,l⟩ z' eq
    change e*f = l*k at eq
    obtain ⟨hf,he⟩ := mem_product.mp z
    obtain ⟨hk,hl⟩ := mem_product.mp z'
    have el : e ∣ l :=
      ((co.of_dvd_left (Nat.dvd_of_mem_divisors he)).of_dvd_right
        (Nat.dvd_of_mem_divisors hk)).dvd_of_dvd_mul_right (by rw [← eq]; exact dvd_mul_right _ _)
    have le : l ∣ e :=
      ((co.of_dvd_left (Nat.dvd_of_mem_divisors hl)).of_dvd_right
        (Nat.dvd_of_mem_divisors hf)).dvd_of_dvd_mul_right (by rw [eq]; exact dvd_mul_right _ _)
    have l1 : e = l := Nat.dvd_antisymm el le
    subst l
    have pos : 0 < e := Nat.pos_of_mem_divisors he
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left pos eq) rfl
  · intro d hd
    obtain ⟨e,he,f,hf,rfl⟩ := mem_mul.mp hd
    exact ⟨(f,e),mem_product.mpr ⟨hf,he⟩,rfl⟩

theorem unitary_split (co : a.Coprime b) (sf : Squarefree a)
    (ea : e ∣ a) (fb : f ∣ b) :
    (e*f).Coprime (a/e*(b/f)) ↔ f.Coprime (b/f) := by
  have ec : e.Coprime (a/e) :=
    Nat.coprime_of_squarefree_mul (by rwa [Nat.mul_div_cancel' ea])
  have eb := (co.of_dvd_left ea).of_dvd_right (Nat.div_dvd_of_dvd fb)
  have fa := (co.symm.of_dvd_left fb).of_dvd_right (Nat.div_dvd_of_dvd ea)
  exact ⟨fun h => (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_left.mp h).2).2,
    fun h => (ec.mul_right eb).mul_left (fa.mul_right h)⟩

theorem joint_recombination (sf : Squarefree a) (le : (a:ℝ) ≤ U)
    (rough : Rough U b) (w : ℕ → ℝ) :
    W U S w (a*b) = (μ a:ℝ) * ∑ f ∈ b.divisors with f.Coprime (b/f),
      (μ f:ℝ) * K U S (b/f) * ∑ e ∈ a.divisors, w (e*f) := by
  have co : a.Coprime b := Nat.coprime_of_dvd fun p hp pa pb =>
    (rough p hp pb).not_ge ((Nat.cast_le.mpr
      (Nat.le_of_dvd (Nat.pos_of_ne_zero sf.ne_zero) pa)).trans le)
  rw [W,sum_filter,split_sum co,sum_filter,Finset.mul_sum]
  refine sum_congr rfl fun f hf => ?_
  rw [mul_ite,mul_zero,Finset.mul_sum,Finset.mul_sum,ite_sum_zero]
  refine sum_congr rfl fun e he => ?_
  have ea := Nat.dvd_of_mem_divisors he
  have fb := Nat.dvd_of_mem_divisors hf
  have pos := Nat.pos_of_ne_zero sf.ne_zero
  have bp := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hf).2
  have ep := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd ea) pos
  have fp := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd fb) bp
  have fac : a*b/(e*f) = a/e*(b/f) := by
    apply Nat.div_eq_of_eq_mul_right (Nat.mul_pos
      (Nat.pos_of_mem_divisors he) (Nat.pos_of_mem_divisors hf))
    rw [mul_mul_mul_comm e f,Nat.mul_div_cancel' ea,Nat.mul_div_cancel' fb]
  have mc := (co.of_dvd_left ea).of_dvd_right fb
  have em : μ a = μ e * μ (a/e) := by
    have ea' : e.Coprime (a/e) :=
      Nat.coprime_of_squarefree_mul (by rwa [Nat.mul_div_cancel' ea])
    simpa only [Nat.mul_div_cancel' ea] using isMultiplicative_moebius.map_mul_of_coprime ea'
  have small : (rad (a/e):ℝ) ≤ U :=
    (Nat.cast_le.mpr (Nat.le_of_dvd pos
      (dvd_trans (rad_dvd _) (Nat.div_dvd_of_dvd ea)))).trans le
  have tail : Rough U (b/f) := fun p hp h => rough p hp (dvd_trans h (Nat.div_dvd_of_dvd fb))
  simp only [fac,unitary_split co sf ea fb,isMultiplicative_moebius.map_mul_of_coprime mc,
    smooth_part_extraction ep.ne' fp.ne' small tail,em]
  split
  · push_cast
    ring
  · rfl

end
end Erdos287.EbadiDiv
