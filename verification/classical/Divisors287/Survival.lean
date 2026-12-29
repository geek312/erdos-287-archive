import Erdos287.Arithmetic

/-! A denominator version of the local obstruction. Separate the multiples
of p before clearing their small cofactors. -/
namespace Erdos287.Denominator
open Finset
noncomputable section
set_option maxHeartbeats 1000000

def mass (S : Finset ℕ) : ℚ := ∑ n ∈ S, (n : ℚ)⁻¹

theorem div_source {p : ℕ} (hp : p.Prime) {S : Finset ℕ} (h : p ∣ (mass S).den) :
    ∃ n ∈ S, p ∣ n := by
  induction S using Finset.induction_on with
  | empty => exact (hp.not_dvd_one (by simpa [mass] using h)).elim
  | @insert a S ha ih =>
    rw [mass,sum_insert ha] at h
    rcases hp.dvd_mul.mp (h.trans (Rat.add_den_dvd _ _)) with g|g
    · refine ⟨a,mem_insert_self _ _,?_⟩
      rw [Rat.den_inv] at g
      split at g
      · exact (hp.not_dvd_one g).elim
      · simpa using g
    · obtain ⟨n,hn,hd⟩ := ih g
      exact ⟨n,mem_insert_of_mem hn,hd⟩

theorem div_total {p : ℕ} (hp : p.Prime) (S : Finset ℕ)
    (h : p ∣ (mass (S.filter (fun n => p ∣ n))).den) : p ∣ (mass S).den := by
  let T := S.filter (fun n => ¬p ∣ n)
  have eq : mass (S.filter (fun n => p ∣ n)) = mass S - mass T := by
    apply eq_sub_of_add_eq
    exact sum_filter_add_sum_filter_not S _ _
  rw [eq] at h
  refine (hp.dvd_mul.mp (h.trans (Rat.sub_den_dvd _ _))).resolve_right (fun hd => ?_)
  obtain ⟨n,hn,hnd⟩ := div_source hp hd
  exact (mem_filter.mp hn).2 hnd

theorem div_of_numerator {p L t : ℕ} (hp : p.Prime) (y : ℚ)
    (ht : 0 < t) (h : t < p) (e : (t:ℚ) = p * L * y) : p ∣ y.den := by
  have s : (t:ℚ) * y.den = p * (L * (y.num:ℚ)) := by
    rw [e, mul_assoc _ y,Rat.mul_den_eq_num,mul_assoc]
  have s' : (t:ℤ) * y.den = p * (L * (y.num:ℤ)) := by exact_mod_cast s
  have d : (p:ℤ) ∣ (t:ℤ) * y.den := ⟨_,s'⟩
  exact (hp.dvd_mul.mp (show p ∣ t * y.den by exact_mod_cast d)).resolve_left
    (fun a => h.not_ge (Nat.le_of_dvd ht a))

/-- When the full cofactor numerator is smaller than p, cancellation
at p is impossible. No integrality assumption on the sum is needed. -/
theorem survives {p M : ℕ} {S : Finset ℕ} (hp : p.Prime)
    (hS : ∀ n ∈ S, 0 < n ∧ n ≤ M) (hb : B (M / p) < p) :
    p ∣ (mass S).den ↔ ∃ n ∈ S, p ∣ n := by
  refine ⟨div_source hp, ?_⟩
  rintro ⟨n,hn,hd⟩
  let T := S.filter (fun m => p ∣ m)
  let V := T.image (fun m => m/p)
  let L := Nat.lcmUpto (M/p)
  have vsub : V ⊆ Icc 1 (M/p) := by
    intro j hj
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hj
    obtain ⟨hh,hq⟩ := mem_filter.mp hm
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (hS m hh).1 hq) hp.pos,
      Nat.div_le_div_right (hS m hh).2⟩
  have hdv : ∀ j ∈ V, j ∣ L := fun _ hj => dvd_lcm (vsub hj)
  have small : ∑ j ∈ V, L/j < p :=
    lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg vsub (f:=fun j => L/j)
      (fun _ _ _ => Nat.zero_le _)) hb
  have pos : 0 < ∑ j ∈ V, L/j := sum_pos
    (fun j hj => Nat.div_pos (Nat.le_of_dvd (Nat.lcmUpto_pos _) (hdv j hj))
      (mem_Icc.mp (vsub hj)).1)
    ⟨_,mem_image_of_mem _ (show n ∈ T from mem_filter.mpr ⟨hn,hd⟩)⟩
  apply div_total hp
  refine div_of_numerator (L:=L) hp (mass T) pos small ?_
  have inj : Set.InjOn (fun m => m/p) (↑T : Set ℕ) := by
    intro a ha b hb' e
    simpa [Nat.div_mul_cancel (mem_filter.mp ha).2,
      Nat.div_mul_cancel (mem_filter.mp hb').2] using congrArg (· * p) e
  rw [mass, mul_sum, Nat.cast_sum]
  dsimp only [V]
  rw [sum_image inj]
  apply sum_congr rfl
  intro m hm
  have hq := (mem_filter.mp hm).2
  have hv : m/p ∈ V := mem_image_of_mem _ hm
  have hq0 : m/p ≠ 0 := Nat.ne_of_gt (mem_Icc.mp (vsub hv)).1
  have p0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [Nat.cast_div (hdv _ hv) (by exact_mod_cast hq0), Nat.cast_div hq p0]
  ring_nf
  simp [mul_comm,mul_left_comm]

end
end Erdos287.Denominator
