import Erdos287GapTheory.OrdinaryMoment

/-! A presieve error polynomial in the dimension. -/
namespace Erdos287.Scheme11Euler
open Finset Erdos287GapTheory Erdos287GapTheory.AffineSieve LocalModel PrimeConditioned
open scoped Classical
noncomputable section

theorem exp_chord {x : ℝ} (hn : 0 ≤ x) (hu : x ≤ 1) :
    Real.exp x - 1 ≤ 2*x := by
  have h := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (1:ℝ))
    (sub_nonneg.mpr hu) hn (by ring)
  simp only [smul_eq_mul,mul_zero,zero_add,mul_one,Real.exp_zero] at h
  nlinarith [Real.exp_one_lt_d9]

theorem product_exponential {d m : ℕ} (hd : 0<d) {S : Finset ℕ} (hs : S ⊆ range m)
    {C : ℝ} (hC : 0 ≤ C) :
    (∏ j ∈ S, (1+C/((d:ℝ)+j+1)^2))-1 ≤ Real.exp (C/d)-1 := by
  let f := fun j : ℕ => C/((d:ℝ)+j+1)^2
  have hpos (j : ℕ) : 0 ≤ f j := by dsimp [f]; positivity
  have ht := shifted_square_tail d m hd
  have hS : (∑ j ∈ S, 1/((d:ℝ)+j+1)^2) ≤ 1/(d:ℝ) :=
    (sum_le_sum_of_subset_of_nonneg hs (fun j _ _ => by positivity)).trans
      (ht.trans (sub_le_self _ (by positivity)))
  have hnorm : (∑ j ∈ S, f j) ≤ C/d := by
    calc
      _ = C*∑ j ∈ S, 1/((d:ℝ)+j+1)^2 := by simp [f,Finset.mul_sum,div_eq_mul_inv]
      _ ≤ _ := by simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hS hC
  let a := ∑ j ∈ S, f j
  have major : (∏ j ∈ S, (1+f j)) ≤ Real.exp a := by
    rw [show Real.exp a = ∏ j ∈ S, Real.exp (f j) by simp [a,Real.exp_sum]]
    exact prod_le_prod (fun j _ => by linarith [hpos j])
      (fun j _ => by linarith [Real.add_one_le_exp (f j)])
  exact sub_le_sub_right (major.trans (Real.exp_le_exp.mpr hnorm)) 1

theorem sieve_euler_exponential {W d T : ℕ} (hW : W≠0) (hd : 0<d) {c : ℝ} (hc : 0≤c) :
    (∏ p : PrimeIndex T (preMod W (d+1)),(1+c/((p.val:ℝ)-1)^2))-1 ≤ Real.exp (c/d)-1 := by
  classical
  let Q := goodPrimes (preMod W (d+1)) T
  let shift := fun p : ℕ => p-(d+2)
  have large (p : ℕ) (hp : p∈Q) : d+2≤p := by
    obtain ⟨_,pr,co⟩ := mem_filter.mp hp
    by_contra! hn
    exact (pr.dvd_iff_not_coprime.mp (prime_dvd_preMod pr hW (Or.inr (by omega)))) co.symm
  have inj : Set.InjOn shift Q := by intro a ha b hb he; have := large a ha; have := large b hb; dsimp [shift] at he; omega
  have sub : Q.image shift ⊆ range (T+1) := by
    apply image_subset_iff.mpr; intro p hp
    have hx := (mem_Icc.mp (mem_filter.mp hp).1).2
    apply mem_range.mpr; dsimp [shift]; omega
  have bound := product_exponential hd sub hc
  rw [prod_image inj] at bound
  rw [prod_coe_sort (goodPrimes (preMod W (d+1)) T) (fun p : ℕ => 1+c/((p:ℝ)-1)^2)]
  apply le_trans _ bound
  apply sub_le_sub_right _ 1
  apply le_of_eq; apply prod_congr rfl; intro p hp
  have hh := large p hp
  dsimp [shift]; rw [Nat.cast_sub hh]; push_cast; ring

theorem sieve_euler_tail {W d T : ℕ} (hW : W≠0) (hd : 0<d) {c : ℝ} (hc : 0≤c)
    (hcd : c ≤ d) :
    (∏ p : PrimeIndex T (preMod W (d+1)),(1+c/((p.val:ℝ)-1)^2))-1 ≤ 2*c/d := by
  refine (sieve_euler_exponential hW hd hc).trans ?_
  rw [mul_div_assoc]
  exact exp_chord (by positivity) ((div_le_one (by positivity : (0:ℝ)<d)).mpr hcd)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℕ}

theorem conditioned_polynomial {W d : ℕ} (hW : W≠0) (hd : 0<d)
    (m : ι) (roots : Roots ι T (preMod W (d+1))) (inj : ∀ p,Function.Injective (roots p))
    {y : (ι→ℕ)→ℝ} {B : ℝ} (hB : 0≤B) (hy : ∀ r∈support T (preMod W (d+1)),|y r|≤B) :
    (2*((Fintype.card (Remaining m):ℝ)+1)*(Fintype.card (Remaining m):ℝ) ≤ d) →
    let P := preMod W (d+1)
    let l := Fintype.card (Remaining m)
    let c := 2*((l:ℝ)+1)*l
    |modelMean (sifted roots m) (fun x => Z roots y x ^ 2)-projectedDiagonal m y T P| ≤
      B^2*(sieveMass P T)^(l+2)*(2*c/d) := by
  intro cap P l c
  have hp (p : PrimeIndex T P) : 3≤p.val := by
    obtain ⟨_,pr,co⟩ := mem_filter.mp p.property
    by_contra! hn
    exact (pr.dvd_iff_not_coprime.mp (prime_dvd_preMod pr hW (Or.inr (by omega)))) co.symm
  have cc : 0≤c := by dsimp [c]; positivity
  exact (conditioned_off_diagonal m roots inj hp hB hy).trans
    (mul_le_mul_of_nonneg_left (sieve_euler_tail (T:=T) hW hd cc cap)
      (mul_nonneg (sq_nonneg _) (pow_nonneg (sum_nonneg fun _ _ => by positivity) _)))

open Ordinary

theorem ordinary_polynomial {W d : ℕ} (hW : W≠0) (hd : 0<d)
    (roots : Roots ι T (preMod W (d+1))) (inj : ∀ p,Function.Injective (roots p))
    {y : (ι→ℕ)→ℝ} {B : ℝ} (hB : 0≤B) (hy : ∀ r∈support T (preMod W (d+1)),|y r|≤B) :
    ((Fintype.card ι:ℝ)^2 ≤ d) →
    let P := preMod W (d+1)
    let c := (Fintype.card ι:ℝ)^2
    |modelMean full (fun x => Z roots y x ^ 2)-diagonal y T P| ≤
      B^2*(sieveMass P T)^(Fintype.card ι)*(2*c/d) := by
  intro bound P c
  have hp (p : PrimeIndex T P) : 3≤p.val := by
    obtain ⟨_,pr,co⟩ := mem_filter.mp p.property
    by_contra! hn
    exact (pr.dvd_iff_not_coprime.mp (prime_dvd_preMod pr hW (Or.inr (by omega)))) co.symm
  exact (ordinary_off_diagonal roots inj hp hB hy).trans
    (mul_le_mul_of_nonneg_left (sieve_euler_tail (T:=T) hW hd (sq_nonneg (Fintype.card ι:ℝ)) bound)
      (mul_nonneg (sq_nonneg _) (pow_nonneg (sum_nonneg fun _ _ => by positivity) _)))

end
end Erdos287.Scheme11Euler
