import Erdos287.Scheme12MainUpper

/-! A finite upper bound in the integral normalization at an arbitrary
pair cutoff, including the auxiliary primes above the first cutoff. -/
namespace Erdos287.Scheme12Abel
open Finset Erdos287GapTheory Erdos287GapTheory.AffineSieve LocalModel PrimeConditioned Ordinary
open Scheme12AuxModel Scheme12MainUpper Scheme11Projection
open Scheme12DoubleBox Scheme12AuxRows Maynard.Cube Transfer
open scoped Classical
noncomputable section

theorem constant_diagonal (ι : Type*) [Fintype ι] [DecidableEq ι] (X P : ℕ) (B : ℝ) :
    diagonal (fun _ : ι → ℕ => B) X P ≤ B^2 * (sieveMass P X)^Fintype.card ι := by
  let box := Fintype.piFinset fun _ : ι => sieveAtoms P X
  let w := fun u : ι → ℕ => ∏ i, ((u i).totient:ℝ)⁻¹
  have eq : (∑ r∈box,w r)=(sieveMass P X)^Fintype.card ι := by
    dsimp only [box,w]; rw [← prod_univ_sum (fun _ : ι => sieveAtoms P X)
      (fun (_ : ι) (n : ℕ) => (n.totient:ℝ)⁻¹)]
    simp [sieveAtoms,sieveMass]
  unfold diagonal
  rw [← eq,← mul_sum]
  refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ?_ ?_) (sq_nonneg _)
  · intro u hu
    refine Fintype.mem_piFinset.mpr fun i => mem_filter.mpr ⟨?_,(supported_factors hu i).1,
      (mem_filter.mp hu).2.2.1.symm.of_dvd_right (dvd_prod_of_mem u (mem_univ i))⟩
    simpa only [Nat.floor_natCast] using Fintype.mem_piFinset.mp (mem_filter.mp hu).1 i
  · exact fun u _ _ => prod_nonneg fun i _ => by positivity

set_option maxHeartbeats 1200000 in
theorem main_to_C {k : ℕ} {f : V (k+2) → ℝ} (hf : ContDiff ℝ 1 f)
    {B : ℝ} (hb : 0 ≤ B) (h : ∀ x, 0 ≤ f x ∧ f x ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {W d T : ℕ} {R N : ℝ}, W ≠ 0 → 0 < d → 1 < N →
      let P := preMod W (d+1)
      let X := ⌊N⌋₊
      let y := fun u : Sites (Fin k) → ℕ => f (logPoint N (unpack u))
      let L := residueDensity P * Real.log N
      let c : ℝ := 12*((k:ℝ)+2)^2
      let G := sieveMass P X
      0 < P → 0 < L → c ≤ (d:ℝ) → T ≤ X → 1 ≤ R → ⌊R⌋₊ ≤ X →
      ∀ (A : Sites (Fin k) → ℕ) (r : Roots (Sites (Fin k)) X P),
        RootLaw A r → (∀ p,Function.Injective (r p)) →
        mainForm (coefficients T P y) none (some none) P T R ≤
          (L^(k+4)*(mean (paired f)+abelError (k+4) P N C)
            + (2*c/d)*(B*G*G)^2*G^k) / sieveMass P R := by
  obtain ⟨C,hC,bd⟩ := diagonal_to_C hf (fun u => (h u).1)
  refine ⟨C,hC,?_⟩
  intro W d T R N hW hd hN P X y L c G hp hl hc ht hR hr A r law inj
  have e := principal_upper hW hd A r law inj ht hr hR hb (y:=y)
    (fun u => h _) (by simpa [c] using hc)
  simp only [Fintype.card_fin] at e
  have m := Scheme11SelbergAux.mass_pos P hR
  have a : diagonal (eraseTwo X P y) X P ≤ L^(k+4)*(mean (paired f)+abelError (k+4) P N C) :=
    ((div_le_iff₀ (pow_pos hl (k+4))).mp (bd hp hN)).trans_eq (mul_comm _ _)
  have b := constant_diagonal (Fin k) X P (B*G*G)
  rw [Fintype.card_fin] at b
  apply e.trans
  rw [← mul_div_assoc,← add_div,mul_assoc (2*c/(d:ℝ))]
  exact div_le_div_of_nonneg_right (add_le_add a (mul_le_mul_of_nonneg_left b
    (show 0 ≤ 2*c/(d:ℝ) by unfold c; positivity))) m.le

end
end Erdos287.Scheme12Abel

