import Erdos287.Scheme14DigitLCM

/-!
Cofactors for one prime-power step. The coverage condition is precisely
a subset-sum condition in ZMod p. The current digit is computed from
the reduced rational sum in the proof.
-/
namespace Erdos287.Scheme14Digit
open Finset Scheme14
noncomputable section
set_option maxHeartbeats 1400000

variable {p n b t D B : ℕ} {A U V : Finset ℕ}

def sites (t : ℕ) (U : Finset ℕ) := U.image (fun j => t*j)

def Cofactors (n p : ℕ) (U : Finset ℕ) : Prop :=
  ∀ j ∈ U, ¬ p ∣ j ∧ j ∣ Nat.lcmUpto n

def Covers (p : ℕ) (U : Finset ℕ) (B : ℕ) : Prop :=
  ∀ x : ZMod p, ∃ V ⊆ U, V.card ≤ B ∧ ∑ j ∈ V, (j : ZMod p)⁻¹ = x

theorem sites_mono (t : ℕ) (v : V ⊆ U) : sites t V ⊆ sites t U :=
  image_mono _ v

theorem site_bound (hp : p.Prime) (e : n+1 = p^(b+1)) (u : Cofactors n p U)
    {x : ℕ} (h : x ∈ sites (n+1) U) :
    x ∣ Nat.lcmUpto (n+1) ∧ ¬ x ∣ Nat.lcmUpto n := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  obtain ⟨nd,d⟩ := u j hj
  have cp : (n+1).Coprime j := by rw [e]; exact (hp.coprime_iff_not_dvd.mpr nd).pow_left _
  refine ⟨cp.mul_dvd_of_dvd_of_dvd (member_lcm (Nat.succ_pos _) le_rfl)
    (d.trans (mono_lcm (Nat.le_succ _))),?_⟩
  intro bad
  have f := (dvd_mul_right _ _).trans bad
  rw [e] at f
  exact higher_power hp (show n < p^(b+1) by omega) f

/-- A denominator from the higher row cannot occur in any earlier row. -/
theorem disjoint_rows {q a : ℕ} (hp : p.Prime) (hq : q.Prime)
    (e : n+1 = p^(b+1)) (f : t+1 = q^(a+1)) (lt : n < t)
    (u : Cofactors n p U) (v : Cofactors t q V) :
    Disjoint (sites (n+1) U) (sites (t+1) V) := by
  refine disjoint_left.mpr fun _ h k => ?_
  exact (site_bound hq f v k).2 ((site_bound hp e u h).1.trans (mono_lcm lt))

/-- Conversion of the row sum to an integer and to its residue. -/
theorem row_sum (hp : p.Prime) (ht : 0 < t) (u : Cofactors n p U)
    (eq : Nat.lcmUpto n = p^b * D) (v : V ⊆ U) :
    ∃ r : ℕ, ((t*D : ℕ):ℚ) * mass (sites t V) = r ∧
      (r : ZMod p) = (D : ZMod p) * ∑ j ∈ V, (j : ZMod p)⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  have dvd (j : ℕ) (h : j ∈ V) : j ∣ D := by
    obtain ⟨nd,d⟩ := u j (v h)
    rw [eq] at d
    exact ((hp.coprime_iff_not_dvd.mpr nd).symm.pow_right b).dvd_of_dvd_mul_left d
  refine ⟨∑ j ∈ V, D/j,?_,?_⟩
  · have inj : Function.Injective (fun j : ℕ => t*j) :=
      fun _ _ h => Nat.eq_of_mul_eq_mul_left ht h
    rw [mass,sites,sum_image inj.injOn,mul_sum,Nat.cast_sum]
    apply sum_congr rfl
    intro j hj
    have jp : 0 < j := Nat.pos_of_dvd_of_pos (u j (v hj)).2 (Nat.lcmUpto_pos _)
    rw [← div_eq_mul_inv,div_eq_iff (by positivity)]
    norm_cast
    rw [mul_left_comm, Nat.div_mul_cancel (dvd j hj)]
  · rw [Nat.cast_sum,mul_sum]
    apply sum_congr rfl
    intro j hj
    have nz : (j : ZMod p) ≠ 0 := by
      rw [Ne,ZMod.natCast_eq_zero_iff]
      exact (u j (v hj)).1
    rw [← div_eq_mul_inv,eq_div_iff nz,← Nat.cast_mul,Nat.div_mul_cancel (dvd j hj)]

/-- At most B sites suffice for the step. -/
theorem digit_step (hp : p.Prime) (e : n+1 = p^(b+1))
    (u : Cofactors n p U) (available : sites (n+1) U ⊆ A) (cov : Covers p U B)
    (h : (mass A).den ∣ Nat.lcmUpto (n+1)) :
    ∃ V ⊆ U, V.card ≤ B ∧ (mass (A \ sites (n+1) V)).den ∣ Nat.lcmUpto n := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨D,eq,nd,d,w⟩ := multiplier hp e
  obtain ⟨m,hm⟩ := (grid (Nat.mul_pos hp.pos (Nat.lcmUpto_pos n))).mp (h.trans d)
  have nz : (D : ZMod p) ≠ 0 := by rw [Ne,ZMod.natCast_eq_zero_iff]; exact nd
  obtain ⟨V,v,bd,ev⟩ := cov ((m : ZMod p)/D)
  obtain ⟨r,hr,re⟩ := row_sum hp (Nat.succ_pos n) u eq v
  rw [ev,mul_div_cancel₀ _ nz] at re
  have a : (p:ℤ) ∣ m-r := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_natCast,re,sub_self]
  obtain ⟨k,hk⟩ := a
  refine ⟨V,v,bd,(grid (Nat.lcmUpto_pos n)).mpr ⟨k,?_⟩⟩
  have sub := (sites_mono (n+1) v).trans available
  have diff : mass (A \ sites (n+1) V) = mass A - mass (sites (n+1) V) :=
    sum_sdiff_eq_sub sub
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero : (p:ℚ) ≠ 0)
  rw [diff,← mul_assoc,← Nat.cast_mul,mul_sub,hm,w,hr]
  exact_mod_cast hk

end
end Erdos287.Scheme14Digit
