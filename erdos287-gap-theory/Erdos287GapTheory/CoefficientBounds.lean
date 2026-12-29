import Erdos287GapTheory.IntervalMoment

namespace Erdos287GapTheory.AffineSieve
open Finset LocalModel
open scoped Classical
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T P : ℕ}

theorem support_count :
    ((support (ι:=ι) T P).card:ℝ) ≤ T*(harmonic T:ℝ)^Fintype.card ι := by
  let s := Icc 1 T
  let w := fun r : ι→ℕ => ∏ i,(r i:ℝ)⁻¹
  have sub : support (ι:=ι) T P ⊆ Fintype.piFinset (fun _ => s) := filter_subset _ _
  calc
    _ = ∑ _r∈support (ι:=ι) T P,(1:ℝ) := by simp
    _ ≤ ∑ r∈support (ι:=ι) T P,(T:ℝ)*w r := by
      apply sum_le_sum; intro r hr
      have h := mem_filter.mp hr
      have pos : 0<(∏ i,r i:ℕ) := prod_pos fun i _ => (mem_Icc.mp (Fintype.mem_piFinset.mp h.1 i)).1
      have ht : ((∏ i,r i:ℕ):ℝ)≤T := by exact_mod_cast h.2.1
      rw [show w r=((∏ i,r i:ℕ):ℝ)⁻¹ by simp [w,prod_inv_distrib],← div_eq_mul_inv,one_le_div (by exact_mod_cast pos)]
      exact ht
    _ ≤ (T:ℝ)*∑ r∈Fintype.piFinset (fun _ : ι => s),w r := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sub
        (fun _ _ _ => prod_nonneg (fun _ _ => by positivity))) (Nat.cast_nonneg _)
    _ = _ := by
      dsimp only [w]
      rw [← prod_univ_sum (fun _ : ι => s) (fun (_ : ι) (r : ℕ) => (r:ℝ)⁻¹)]
      simp [s,harmonic_eq_sum_Icc]

/-- Uniform logarithmic control of every transformed coefficient. Factoring
r_i=d_i s_i preserves the totient product because the original product is squarefree. -/
theorem coefficient_bound {y : (ι→ℕ)→ℝ} {B : ℝ} (hB : 0≤B)
    (hy : ∀ r∈support T P,|y r|≤B) {d : ι→ℕ} (hd : d∈support T P) :
    |coefficients T P y d| ≤ B*((1+Real.log T)^2)^Fintype.card ι * (sieveMass P T)^Fintype.card ι := by
  classical
  let S := (support T P).filter (fun r => ∀ i,d i∣r i)
  let q := fun (r : ι→ℕ) i => r i/d i
  let box := Fintype.piFinset fun _ : ι => sieveAtoms P T
  let w := fun r : ι→ℕ => ∏ i,((r i).totient:ℝ)⁻¹
  have ds (i : ι) := (supported_factors hd i).1
  have rate (i : ι) : (d i:ℝ)/((d i).totient:ℝ) ≤ (1+Real.log T)^2 := by
    have hi := mem_Icc.mp (Fintype.mem_piFinset.mp (mem_filter.mp hd).1 i)
    have hp : 0<(d i:ℝ) := by exact_mod_cast hi.1
    have hlog := Real.log_le_log hp (show (d i:ℝ) ≤ (T:ℝ) by exact_mod_cast hi.2)
    have hn := Real.log_nonneg (show 1≤(d i:ℝ) by exact_mod_cast hi.1)
    have H := inv_density_le (P:=d i) hi.1
    rw [residueDensity,inv_div] at H
    exact H.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)
  have inj : Set.InjOn q S := by
    intro r hr s hs eq; funext i
    have H := congrArg (fun v : ι→ℕ => v i*d i) eq
    simpa [q,Nat.div_mul_cancel ((mem_filter.mp hr).2 i),Nat.div_mul_cancel ((mem_filter.mp hs).2 i)] using H
  have data (r : ι→ℕ) (hr : r∈S) (i : ι) :
      (r i).totient=(d i).totient*(q r i).totient ∧ q r i∈sieveAtoms P T := by
    obtain ⟨hr,hdiv⟩ := mem_filter.mp hr
    have eq : d i*q r i=r i := Nat.mul_div_cancel' (hdiv i)
    have sqf := (supported_factors hr i).1
    have hc : (d i).Coprime (q r i) := Nat.coprime_of_squarefree_mul (eq ▸ sqf)
    have hv : q r i∣r i := eq ▸ dvd_mul_left _ _
    have hi := mem_Icc.mp (Fintype.mem_piFinset.mp (mem_filter.mp hr).1 i)
    have hpos : 0<q r i := Nat.div_pos (Nat.le_of_dvd hi.1 (hdiv i)) (Nat.pos_of_ne_zero (ds i).ne_zero)
    exact ⟨eq ▸ Nat.totient_mul hc,mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos,by
      simpa using (Nat.le_of_dvd hi.1 hv).trans hi.2⟩,sqf.squarefree_of_dvd hv,
      (mem_filter.mp hr).2.2.1.symm.of_dvd_right (hv.trans (dvd_prod_of_mem r (mem_univ i)))⟩⟩
  let D := ∏ i,(d i:ℝ)/((d i).totient:ℝ)
  have posD : 0≤D := prod_nonneg fun _ _ => by positivity
  have Dbound : D≤((1+Real.log T)^2)^Fintype.card ι := by
    simpa only [D,prod_const,card_univ] using prod_le_prod (s:=univ) (fun (i : ι) _ => by positivity : ∀ i∈univ,0≤(d i:ℝ)/((d i).totient:ℝ)) (fun i _ => rate i)
  have abs_mu (i : ι) : |((ArithmeticFunction.moebius (d i):ℤ):ℝ)|=1 := by exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree (ds i)
  have wt (r : ι→ℕ) (hr : r∈S) :
      |(∏ i,((ArithmeticFunction.moebius (d i):ℤ):ℝ)*(d i:ℝ))*(y r/∏ i,((r i).totient:ℝ))| =
      |y r| * (D*w (q r)) := by
    simp only [abs_mul,Finset.abs_prod,abs_mu,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _),one_mul,abs_div]
    have ht : (∏ i,((r i).totient:ℝ)) = (∏ i,((d i).totient:ℝ))*(∏ i,((q r i).totient:ℝ)) := by
      rw [← prod_mul_distrib]; apply prod_congr rfl; intro i _; exact_mod_cast (data r hr i).1
    rw [ht]; dsimp only [D,w]; rw [prod_div_distrib,prod_inv_distrib]; simp [div_eq_mul_inv]; ring
  unfold coefficients
  rw [mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ r∈S,(B*D)*w (q r) := by
      apply sum_le_sum; intro r hr; rw [Nat.cast_prod,wt r hr,mul_assoc]
      exact mul_le_mul_of_nonneg_right (hy r (mem_filter.mp hr).1) (mul_nonneg posD (prod_nonneg fun _ _ => by positivity))
    _ = (B*D)*∑ r∈S.image q,w r := by rw [← mul_sum,sum_image inj]
    _ ≤ (B*D)*∑ r∈box,w r := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hB posD)
      exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr (fun r hr => Fintype.mem_piFinset.mpr fun i => (data r hr i).2))
        (fun _ _ _ => prod_nonneg fun _ _ => by positivity)
    _ ≤ _ := by
      have eq : (∑ r∈box,w r)=(sieveMass P T)^Fintype.card ι := by
        dsimp only [box,w]; rw [← prod_univ_sum (fun _ : ι => sieveAtoms P T) (fun (_ : ι) (n : ℕ) => (n.totient:ℝ)⁻¹)]
        simp [sieveAtoms,sieveMass]
      rw [eq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Dbound hB) (pow_nonneg (sum_nonneg fun _ _ => by positivity) _)

theorem coefficient_total {y : (ι→ℕ)→ℝ} {B : ℝ} (hB : 0≤B)
    (hy : ∀ r∈support T P,|y r|≤B) :
    let k := Fintype.card ι
    (∑ d∈support T P,|coefficients T P y d|) ≤
      (T*(harmonic T:ℝ)^k)*(B*((1+Real.log T)^2)^k*(sieveMass P T)^k) := by
  intro k
  let M := B*((1+Real.log T)^2)^k*(sieveMass P T)^k
  have hM : 0≤M := mul_nonneg (mul_nonneg hB (pow_nonneg (sq_nonneg _) _))
    (pow_nonneg (sum_nonneg fun _ _ => by positivity) _)
  calc
    _ ≤ ∑ _d∈support (ι:=ι) T P,M := sum_le_sum fun _ hd => coefficient_bound hB hy hd
    _ = ((support (ι:=ι) T P).card:ℝ)*M := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right support_count hM

theorem first_moment_remainder {q : ℕ→ℕ} {k W D₀ T N : ℕ} (hw : 0<W)
    (hdiv : Constellation.lcmSet (Constellation.D q k)∣W)
    {y : (Constellation.D q k→ℕ)→ℝ} {B : ℝ} (hB : 0≤B)
    (hy : ∀ r∈support T (preMod W D₀),|y r|≤B) :
    let P := preMod W D₀
    let S := support T P
    let l := coefficients T P y
    let A := fun i : Constellation.D q k => W/i.val
    let K := Fintype.card (Constellation.D q k)
    |(∑ n∈window N, (if P∣n then (1:ℝ) else 0)*weight A S l n) -
      (3*(N:ℝ)/(5*P))*algebraic l ordinaryKernel T P| ≤
      2*((T*(harmonic T:ℝ)^K)*(B*((1+Real.log T)^2)^K*(sieveMass P T)^K))^2 := by
  intro P S l A K
  exact (tree_first_moment (N:=N) (D₀:=D₀) hw hdiv l).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg (fun _ _ => abs_nonneg _)) (coefficient_total hB hy) _) (by norm_num))
end
end Erdos287GapTheory.AffineSieve
