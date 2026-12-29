import Erdos287.SieveWeights.Weights

/-! Grouping the fourth power of a divisor sum by the vector of its
coordinatewise least common multiples. -/
namespace Erdos287.Denominator
open Finset
noncomputable section
set_option maxHeartbeats 1500000

variable {k : ℕ} (A : IntegerTemplate k) (lam : (Fin k → ℕ) →₀ ℝ)

def freq (d : Fin 4 → Fin k → ℕ) (i : Fin k) := univ.lcm (fun j => d j i)

def box (k : ℕ) (X : ℝ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k => Ioc 0 ⌊X⌋₊).filter
    (fun q => ((∏ i, q i:ℕ):ℝ) ≤ X)

def rows (n : ℕ) : Finset (Fin 4 → Fin k → ℕ) :=
  Fintype.piFinset fun _ => lam.support.filter (fun d => ∀ i, d i ∣ A.primeForm i n)

theorem point_rows (n : ℕ) (h : ∀ d, |lam d| ≤ 1) :
    A.maynardWeight lam n ^ 2 ≤ ((rows A lam n).card:ℝ) := by
  let t := lam.support.filter (fun d => ∀ i, d i ∣ A.primeForm i n)
  have b : |∑ d ∈ t, lam d| ≤ (t.card:ℝ) := by
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun d (_ : d ∈ t) => h d)).trans
      (by simp))
  have e : (rows A lam n).card = t.card ^ 4 := by
    rw [rows,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin]
  rw [e,Nat.cast_pow]
  change ((∑ d ∈ t, lam d) ^ 2) ^ 2 ≤ (t.card:ℝ)^4
  simpa only [show (4:ℕ)=2*2 by rfl,pow_mul,sq_abs] using
    pow_le_pow_left₀ (abs_nonneg _) b 4

theorem pack {X R : ℝ} (hr : R^4 ≤ X)
    (hs : ∀ d ∈ lam.support, ((∏ i, d i:ℕ):ℝ) ≤ R)
    {n : ℕ} {d : Fin 4 → Fin k → ℕ} (hd : d ∈ rows A lam n) :
    freq d ∈ box k X ∧ ∀ i, freq d i ∣ A.primeForm i n := by
  have hx := Fintype.mem_piFinset.mp hd
  have dv : ∀ i, freq d i ∣ A.primeForm i n := fun i =>
    lcm_dvd fun j _ => (mem_filter.mp (hx j)).2 i
  have hp : ∀ i, 0 < freq d i := fun i =>
    Nat.pos_of_dvd_of_pos (dv i) (Nat.succ_pos _)
  have b : ((∏ i, freq d i:ℕ):ℝ) ≤ X := by
    calc
      _ ≤ ((∏ i, ∏ j, d j i:ℕ):ℝ) := by
        norm_cast
        exact prod_le_prod fun i _ => Nat.le_of_dvd (prod_pos fun j _ =>
          Nat.pos_of_dvd_of_pos ((mem_filter.mp (hx j)).2 i) (Nat.succ_pos _))
          (lcm_dvd_prod _ _)
      _ = ∏ j, ((∏ i, d j i:ℕ):ℝ) := by rw [prod_comm,Nat.cast_prod]
      _ ≤ ∏ _ : Fin 4, R := Finset.prod_le_prod₀
        (fun j _ => Nat.cast_nonneg _) (fun j _ => hs _ (mem_filter.mp (hx j)).1)
      _ ≤ X := by simpa using hr
  refine ⟨mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_,b⟩,dv⟩
  intro i
  have he := Nat.le_of_dvd (prod_pos (s:=univ) fun j _ => hp j)
    (dvd_prod_of_mem (freq d) (mem_univ i))
  exact mem_Ioc.mpr ⟨hp i,Nat.le_floor ((Nat.cast_le.mpr he).trans b)⟩

def multiplicity (q : Fin k → ℕ) : ℝ := ∏ i, ((q i).divisors.card:ℝ)^4

theorem collected {X R : ℝ} (hr : R^4 ≤ X)
    (hs : ∀ d ∈ lam.support, ((∏ i, d i:ℕ):ℝ) ≤ R) (n : ℕ) :
    ((rows A lam n).card:ℝ) ≤
      ∑ q ∈ box k X, if ∀ i, q i ∣ A.primeForm i n then multiplicity q else 0 := by
  have hm : ∀ d ∈ rows A lam n, freq d ∈ box k X := fun d hd => (pack A lam hr hs hd).1
  rw [show ((rows A lam n).card:ℝ) = ∑ _ ∈ rows A lam n, (1:ℝ) by simp,
    ← sum_fiberwise_of_maps_to hm]
  refine sum_le_sum fun q hq => ?_
  let B := (rows A lam n).filter (fun d => freq d = q)
  rw [sum_const,nsmul_eq_mul,mul_one]
  split
  · let P := Fintype.piFinset (fun i => (q i).divisors)
    have h : B ⊆ Fintype.piFinset (fun _ : Fin 4 => P) := by
      intro d hd
      obtain ⟨_,e⟩ := mem_filter.mp hd
      apply Fintype.mem_piFinset.mpr
      intro j
      refine Fintype.mem_piFinset.mpr fun i => Nat.mem_divisors.mpr ⟨?_,?_⟩
      · rw [← e]
        exact dvd_lcm (f:=fun a => d a i) (mem_univ j)
      exact (mem_Ioc.mp (Fintype.mem_piFinset.mp (mem_filter.mp hq).1 i)).1.ne'
    have hd := card_le_card h
    change (B.card:ℝ) ≤ _
    rw [Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin] at hd
    unfold P at hd
    rw [Fintype.card_piFinset] at hd
    unfold multiplicity
    rw [prod_pow]
    exact_mod_cast hd
  · rename_i bad
    have empty : B = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro d hd
      obtain ⟨u,e⟩ := mem_filter.mp hd
      exact bad (e ▸ (pack A lam hr hs u).2)
    change (B.card:ℝ) ≤ 0
    simp [empty]

end
end Erdos287.Denominator
