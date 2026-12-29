import Erdos287.Scheme16EndpointLocal

/-! After scaling by the preceding prime power, the off-row mass has denominator prime to p. -/
namespace Erdos287.Scheme16Extension
open Filter Finset Real Scheme14 Scheme14Digit Scheme15Completion
noncomputable section
set_option maxHeartbeats 1200000

variable {M p k : ℕ} {A : Finset ℕ}

theorem foreign (hp : p.Prime) (off : ∀ n ∈ A, ¬p^(k+1) ∣ n) :
    ¬ p ∣ ((p:ℚ)^k * mass A).den := by
  rw [mass,mul_sum]
  induction A using Finset.induction_on with
  | empty => simpa using hp.not_dvd_one
  | @insert n A nn ih =>
    rw [sum_insert nn]
    have nd := off n (mem_insert_self _ _)
    have nz : n ≠ 0 := by intro z; exact nd (z.symm ▸ dvd_zero _)
    have q : ¬p ∣ ((p:ℚ)^k * (n:ℚ)⁻¹).den := by
      rw [local_den hp,Rat.den_inv_of_ne_zero (by exact_mod_cast nz)]
      have x : n.factorization p ≤ k := Nat.le_of_not_lt (fun bad =>
        nd ((hp.pow_dvd_iff_le_factorization nz).mpr bad))
      simpa using x
    intro bad
    exact (hp.dvd_mul.mp (bad.trans (Rat.add_den_dvd _ _))).elim q
      (ih (fun a ha => off a (mem_insert_of_mem ha)))

theorem local_row (M : ℕ) (hp : p.Prime) (A : Finset ℕ) :
    ¬ p ∣ (rowSum M p A / p).den ↔ (mass A).den.factorization p ≤ Nat.log p (Nat.sqrt M) := by
  have sub : selection M p A ⊆ A := filter_subset _ _
  have rem : ¬ p ∣ ((p:ℚ)^(Nat.log p (Nat.sqrt M))*mass (A \ selection M p A)).den := by
    apply foreign hp
    intro n hn dv
    exact (mem_sdiff.mp hn).2 (mem_filter.mpr ⟨(mem_sdiff.mp hn).1,dv⟩)
  have s : mass (A \ selection M p A) = mass A - mass (selection M p A) :=
    sum_sdiff_eq_sub sub
  let r := (p:ℚ)^(Nat.log p (Nat.sqrt M))
  have j : r*mass A = r*mass (selection M p A) + r*mass (A \ selection M p A) := by
    rw [s,mul_sub];ring
  rw [row_identity hp,← local_den hp]
  change ¬p ∣ (r * mass (selection M p A)).den ↔ ¬p ∣ (r * mass A).den
  constructor
  · rw [j]
    intro h bad
    exact (hp.dvd_mul.mp (bad.trans (Rat.add_den_dvd _ _))).elim h rem
  · intro h
    rw [show r*mass (selection M p A) = r*mass A - r*mass (A \ selection M p A)
      by rw [s,mul_sub];ring]
    intro bad
    exact (hp.dvd_mul.mp (bad.trans (Rat.sub_den_dvd _ _))).elim h rem

theorem high_rows_iff (M : ℕ) (A : Finset ℕ) :
    HighRows M A ↔ (mass A).den ∣ Nat.lcmUpto (Nat.sqrt M) := by
  rw [← Nat.factorization_prime_le_iff_dvd (mass A).den_ne_zero (Nat.lcmUpto_ne_zero _)]
  exact forall_congr' fun p => forall_congr' fun hp => by
    rw [local_row M hp,Nat.factorization_lcmUpto _ hp]

theorem high_sites {n : ℕ} (h : 0<n) :
    ¬ n ∣ Nat.lcmUpto (Nat.sqrt M) ↔ ∃ p : ℕ, p.Prime ∧ tier M p ∣ n := by
  constructor
  · intro nd
    by_contra! no
    apply nd
    rw [← Nat.factorization_prime_le_iff_dvd h.ne' (Nat.lcmUpto_ne_zero _)]
    intro p pr
    rw [Nat.factorization_lcmUpto _ pr]
    exact Nat.le_of_not_lt fun g => no p pr ((pr.pow_dvd_iff_le_factorization h.ne').mpr g)
  rintro ⟨p,pr,dv⟩ d
  exact higher_power pr (Nat.lt_pow_succ_log_self pr.one_lt _) (dv.trans d)

end
end Erdos287.Scheme16Extension
