import Erdos287GapTheory.SharedPrimes

namespace Erdos287GapTheory.AffineSieve
open Finset

private theorem gcd_coprime_product (x : ℕ) {a b : ℕ} (hab : a.Coprime b) :
    x.gcd (a*b) = x.gcd a * x.gcd b := by
  have h := (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime (x:=x.gcd (a*b)) hab).mpr
    (Nat.gcd_dvd_right x (a*b))
  rw [Nat.gcd_assoc, Nat.gcd_eq_right (dvd_mul_right a b),Nat.gcd_assoc,
    Nat.gcd_eq_right (dvd_mul_left b a)] at h
  exact h.symm

private theorem gcd_tuple_prod {ι : Type*} (x : ℕ) (s : Finset ι) (v : ι→ℕ)
    (hv : Pairwise fun i j => (v i).Coprime (v j)) :
    x.gcd (∏ j∈s, v j) = ∏ j∈s, x.gcd (v j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hc : (v a).Coprime (∏ j∈s, v j) :=
      Nat.coprime_prod_right_iff.mpr fun j hj => hv (fun h => ha (h ▸ hj))
    rw [prod_insert ha,prod_insert ha,gcd_coprime_product _ hc,ih]

/-- In the first principal moment both tuples have the same product after
averaging. Their common-prime assignments form a matrix of coordinate gcds.
Row and column products recover the original pair exactly. -/
theorem gcd_grid_marginals {ι : Type*} [Fintype ι] (r s : ι→ℕ)
    (hr : Pairwise fun i j => (r i).Coprime (r j))
    (hs : Pairwise fun i j => (s i).Coprime (s j))
    (he : (∏ i, r i)=∏ i, s i) :
    (∀ i, (∏ j, (r i).gcd (s j))=r i) ∧
    (∀ j, (∏ i, (r i).gcd (s j))=s j) := by
  constructor
  · intro i
    rw [← gcd_tuple_prod _ _ _ hs,← he]
    exact Nat.gcd_eq_left (dvd_prod_of_mem r (mem_univ i))
  · intro j
    simp_rw [Nat.gcd_comm _ (s j)]
    rw [← gcd_tuple_prod _ _ _ hr,he]
    exact Nat.gcd_eq_left (dvd_prod_of_mem s (mem_univ j))

/-- Distinct pairs on this domain give distinct gcd matrices, so bounding
the exceptional cells of a matrix introduces no multiplicity factor. -/
theorem gcd_grid_injective {ι : Type*} [Fintype ι] :
    Set.InjOn (fun rs : (ι→ℕ)×(ι→ℕ) => fun i j => (rs.1 i).gcd (rs.2 j))
      {rs | Pairwise (fun i j => (rs.1 i).Coprime (rs.1 j)) ∧
            Pairwise (fun i j => (rs.2 i).Coprime (rs.2 j)) ∧
            (∏ i, rs.1 i) = ∏ i, rs.2 i} := by
  rintro ⟨r,s⟩ ⟨hr,hs,he⟩ ⟨r',s'⟩ ⟨hr',hs',he'⟩ h
  have ha := gcd_grid_marginals r s hr hs he
  have hb := gcd_grid_marginals r' s' hr' hs' he'
  have eq (i j : ι) : (r i).gcd (s j) = (r' i).gcd (s' j) := congrFun (congrFun h i) j
  apply Prod.ext
  · funext i; exact (ha.1 i).symm.trans ((prod_congr rfl fun j _ => eq i j).trans (hb.1 i))
  · funext j; exact (ha.2 j).symm.trans ((prod_congr rfl fun i _ => eq i j).trans (hb.2 j))

/-- A cell carrying C for each marked prime has mass at most 1+C exp(C)/d. -/
theorem weighted_exceptional_cell {C : ℝ} (hC : 0≤C) {W d : ℕ} (hW : W≠0) (hd : 0<d) (R : ℝ) :
    (∑ n∈sieveAtoms (preMod W (d+1)) R, C^n.primeFactors.card * (n.totient:ℝ)⁻¹^2) ≤
      1 + C*Real.exp C/d := by
  classical
  let s := sieveAtoms (preMod W (d+1)) R
  let t := range (⌊R⌋₊+1)
  let v := fun j : ℕ => d+2+j
  let Q := t.image v
  let f := fun p : ℕ => C*((((p-1:ℕ):ℝ)⁻¹)^2)
  have primes (n : ℕ) (hn : n∈s) : n.primeFactors ∈ Q.powerset := by
    obtain ⟨hI,hs,hc⟩ := mem_filter.mp hn
    apply mem_powerset.mpr
    intro p hp
    obtain ⟨hp,hpn,_⟩ := Nat.mem_primeFactors.mp hp
    have h0 : d+1<p := by
      by_contra! h
      exact (hp.dvd_iff_not_coprime.mp (prime_dvd_preMod hp hW (Or.inr h))) (hc.of_dvd_right hpn).symm
    exact mem_image.mpr ⟨p-(d+2),mem_range.mpr (by
      have := Nat.le_of_dvd (mem_Icc.mp hI).1 hpn
      have := (mem_Icc.mp hI).2; omega),by dsimp [v]; omega⟩
  have inj : Set.InjOn Nat.primeFactors s := by
    intro a ha b hb h
    have eq := congrArg (fun S : Finset ℕ => ∏ p∈S,p) h
    simpa only [Nat.prod_primeFactors_of_squarefree (mem_filter.mp ha).2.1,
      Nat.prod_primeFactors_of_squarefree (mem_filter.mp hb).2.1] using eq
  have term (n : ℕ) (hn : n∈s) : C^n.primeFactors.card * (n.totient:ℝ)⁻¹^2 = ∏ p∈n.primeFactors, f p := by
    have hs := (mem_filter.mp hn).2.1
    dsimp only [f]
    rw [prod_mul_distrib,prod_const]
    rw [Nat.totient_eq_div_primeFactors_mul,Nat.prod_primeFactors_of_squarefree hs,
      Nat.div_self (Nat.pos_of_ne_zero hs.ne_zero),one_mul,Nat.cast_prod,← prod_inv_distrib,← prod_pow]
  have hu : (∑ n∈s, C^n.primeFactors.card * (n.totient:ℝ)⁻¹^2) ≤ ∏ p∈Q, (1+f p) := by
    rw [sum_congr rfl term,← sum_image (f:=fun S : Finset ℕ => ∏ p∈S,f p) inj,prod_one_add]
    exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr primes)
      (fun S _ _ => prod_nonneg fun p _ => mul_nonneg hC (sq_nonneg _))
  apply hu.trans
  dsimp only [Q]
  rw [prod_image (by intro a _ b _ h; dsimp [v] at h; omega)]
  have eq (j : ℕ) : f (v j)=C/((d:ℝ)+j+1)^2 := by
    have hn : d+2+j-1=d+j+1 := by omega
    simp [f,v,hn,div_eq_mul_inv]
  simp_rw [eq]
  have h := bad_prime_product hd (S:=t) (m:=⌊R⌋₊+1) (by rfl) (C:=C) hC
  linarith

/-- An off-diagonal gcd cell has total absolute mass at most 1+e/d.
The term 1 is the empty prime assignment in that cell. -/
theorem off_diagonal_cell {W d : ℕ} (hW : W≠0) (hd : 0<d) (R : ℝ) :
    (∑ n∈sieveAtoms (preMod W (d+1)) R, (n.totient:ℝ)⁻¹^2) ≤
      1 + Real.exp 1/d := by
  simpa using weighted_exceptional_cell (C:=1) zero_le_one hW hd R

/-- A pair off the diagonal must have a non-unit entry away from the
matrix diagonal. -/
theorem different_tuples_have_crossing {ι : Type*} [Fintype ι] (r s : ι→ℕ)
    (hr : Pairwise fun i j => (r i).Coprime (r j))
    (hs : Pairwise fun i j => (s i).Coprime (s j))
    (he : (∏ i, r i)=∏ i, s i) (hn : r≠s) :
    ∃ i j, i≠j ∧ (r i).gcd (s j)≠1 := by
  classical
  by_contra! hall
  obtain ⟨row,col⟩ := gcd_grid_marginals r s hr hs he
  apply hn; funext i
  have hrow : (∏ j, (r i).gcd (s j)) = (r i).gcd (s i) :=
    prod_eq_single i (fun j _ hj => hall i j hj.symm) (by simp)
  have hcol : (∏ j, (r j).gcd (s i)) = (r i).gcd (s i) :=
    prod_eq_single i (fun j _ hj => hall j i hj) (by simp)
  exact (row i).symm.trans (hrow.trans (hcol.symm.trans (col i)))

/-- After assigning an exceptional prime to its matrix cell, the total
positive majorant of all nonempty exceptional assignments is bounded
uniformly in the cutoff R. Ordinary coordinates have normalized mass one. -/
theorem exceptional_grid_mass {α : Type*} [Fintype α] [DecidableEq α]
    (U : Finset α) {W d : ℕ} (hW : W≠0) (hd : 0<d) {R : ℝ} (hR : 1≤R) :
    let P := preMod W (d+1)
    let s := sieveAtoms P R
    let f := fun (a : α) (n : ℕ) => if a∈U then ((n.totient:ℝ)⁻¹)^2 else atomProb P R n
    (∑ v∈Fintype.piFinset (fun _ : α => s),
      if ∃ a∈U, v a≠1 then ∏ a, f a (v a) else 0) ≤ (1+Real.exp 1/d)^U.card-1 := by
  classical
  intro P s f
  let Ω := Fintype.piFinset fun _ : α => s
  have hone : 1∈s := by simp [s,sieveAtoms,Nat.one_le_floor_iff _|>.mpr hR]
  have hmass : 0<sieveMass P R := by
    apply sum_pos' (fun _ _ => by positivity)
    exact ⟨1,hone,by simp⟩
  have ordinary : ∑ n∈s, atomProb P R n = 1 := by
    simp only [atomProb,← sum_div]; exact div_self hmass.ne'
  let g := fun a n => if a∈U → n=1 then f a n else 0
  have remain (a : α) : ∑ n∈s, g a n = 1 := by
    by_cases ha : a∈U
    · simp [g,f,ha,hone]
    · simpa [g,f,ha] using ordinary
  have sub (v : α→ℕ) :
      (if ∃ a∈U, v a≠1 then ∏ a, f a (v a) else 0) =
        (∏ a, f a (v a)) - ∏ a, g a (v a) := by
    dsimp only [g]
    rw [Fintype.prod_ite_zero]
    by_cases h : ∃ a∈U, v a≠1
    · obtain ⟨a,ha,hn⟩ := h
      rw [if_pos ⟨a,ha,hn⟩,if_neg (fun H => hn (H a ha)),sub_zero]
    · rw [if_neg h,if_pos (fun a ha => by_contra fun hn => h ⟨a,ha,hn⟩),sub_self]
  simp_rw [sub,sum_sub_distrib]
  rw [← Finset.prod_univ_sum (fun _ : α => s) f,← Finset.prod_univ_sum (fun _ : α => s) g]
  simp_rw [remain]
  simp only [prod_const_one,sub_le_sub_iff_right]
  let C : ℝ := 1+Real.exp 1/d
  have hc (a : α) : (∑ n∈s, f a n) ≤ if a∈U then C else 1 := by
    by_cases ha : a∈U
    · simpa [f,ha,C,P,s] using off_diagonal_cell hW hd R
    · simp [f,ha,ordinary]
  calc
    _ ≤ ∏ a, (if a∈U then C else 1) := prod_le_prod (fun a _ => sum_nonneg (fun n _ => by
      dsimp only [f]; split_ifs
      · positivity
      · exact div_nonneg (by positivity) hmass.le)) (fun a _ => hc a)
    _ = _ := by rw [Finset.prod_ite]; simp [C]

theorem supported_pairwise {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T P : ℕ} {r : ι→ℕ} (h : r∈support T P) : Pairwise fun i j => (r i).Coprime (r j) := by
  classical
  intro i j hij
  have hd : r i * r j ∣ ∏ t, r t := by
    have hj : j∈univ.erase i := mem_erase.mpr ⟨hij.symm,mem_univ _⟩
    have hh := dvd_prod_of_mem r hj
    rw [← mul_prod_erase univ r (mem_univ i)]
    exact mul_dvd_mul_left _ hh
  exact Nat.coprime_of_squarefree_mul ((mem_filter.mp h).2.2.2.squarefree_of_dvd hd)

/-- Sum the absolute unweighted crossing kernel over the project's tuple
support. Each diagonal totient mass is normalized by G; off the diagonal
there are two totient denominators. -/
theorem first_crossing_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W d : ℕ} (hW : W≠0) (hd : 0<d) {R : ℝ} (hR : 1≤R) :
    let P := preMod W (d+1)
    let S := support (ι:=ι) ⌊R⌋₊ P
    let H := (S×ˢS).filter (fun rs => rs.1≠rs.2 ∧ (∏ i, rs.1 i) = ∏ i, rs.2 i)
    let U := (univ : Finset (ι×ι)).filter (fun ij => ij.1≠ij.2)
    let cell := fun (ij : ι×ι) (n : ℕ) =>
      if ij∈U then ((n.totient:ℝ)⁻¹)^2 else atomProb P R n
    (∑ rs∈H, ∏ ij, cell ij ((rs.1 ij.1).gcd (rs.2 ij.2))) ≤
      (1+Real.exp 1/d)^U.card-1 := by
  classical
  intro P S H U cell
  let s := sieveAtoms P R
  let Ω := Fintype.piFinset fun _ : ι×ι => s
  let v := fun (rs : (ι→ℕ)×(ι→ℕ)) (ij : ι×ι) => (rs.1 ij.1).gcd (rs.2 ij.2)
  let mass := fun a : ι×ι→ℕ => if ∃ ij∈U, a ij≠1 then ∏ ij, cell ij (a ij) else 0
  have ht {rs : (ι→ℕ)×(ι→ℕ)} (h : rs∈H) := mem_filter.mp h
  have domain {rs : (ι→ℕ)×(ι→ℕ)} (h : rs∈H) :=
    And.intro (supported_pairwise (mem_product.mp (ht h).1).1)
      (And.intro (supported_pairwise (mem_product.mp (ht h).1).2) (ht h).2.2)
  have hi : Set.InjOn v H := by
    intro a ha b hb he
    exact gcd_grid_injective (domain ha) (domain hb) (by
      funext i j; exact congrFun he (i,j))
  have hmem (a : (ι→ℕ)×(ι→ℕ)) (ha : a∈H) : v a∈Ω := by
    apply Fintype.mem_piFinset.mpr
    intro ij
    have hr := mem_filter.mp ((mem_product.mp (ht ha).1).1)
    have hb := mem_Icc.mp (Fintype.mem_piFinset.mp hr.1 ij.1)
    have hv := Nat.gcd_dvd_left (a.1 ij.1) (a.2 ij.2)
    have hv' := hv.trans (dvd_prod_of_mem a.1 (mem_univ ij.1))
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left _ hb.1,(Nat.le_of_dvd hb.1 hv).trans hb.2⟩,
      hr.2.2.2.squarefree_of_dvd hv',hr.2.2.1.symm.of_dvd_right hv'⟩
  have hm (a : (ι→ℕ)×(ι→ℕ)) (ha : a∈H) :
      (∏ ij, cell ij ((a.1 ij.1).gcd (a.2 ij.2))) = mass (v a) := by
    obtain ⟨hi,hj,he⟩ := domain ha
    obtain ⟨i,j,hij,hg⟩ := different_tuples_have_crossing _ _ hi hj he (ht ha).2.1
    dsimp only [mass]
    rw [if_pos (show ∃ t∈U, v a t≠1 from ⟨(i,j),mem_filter.mpr ⟨mem_univ _,hij⟩,hg⟩)]
  rw [sum_congr rfl hm,← sum_image (f:=mass) hi]
  apply le_trans _ (exceptional_grid_mass U hW hd hR)
  apply sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hmem)
  intro a _ _
  dsimp only [mass]
  split_ifs
  · apply prod_nonneg; intro t _
    dsimp only [cell]
    split_ifs
    · positivity
    · exact div_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity)
  · exact le_rfl

/-- Allow primes appearing on only one side of the prime-conditioned
second moment. The leftover entry in each row/column recovers that
coordinate even when the tuple products differ. -/
theorem unmatched_marginals {ι : Type*} [Fintype ι] (r s : ι→ℕ)
    (hr : Pairwise fun i j => (r i).Coprime (r j))
    (hs : Pairwise fun i j => (s i).Coprime (s j)) :
    (∀ i, (r i/(r i).gcd (∏ j, s j)) * (∏ j, (r i).gcd (s j)) = r i) ∧
    (∀ j, (s j/(s j).gcd (∏ i, r i)) * (∏ i, (r i).gcd (s j)) = s j) := by
  constructor
  · intro i; rw [← gcd_tuple_prod _ _ _ hs]
    exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  · intro j; simp_rw [Nat.gcd_comm _ (s j)]
    rw [← gcd_tuple_prod _ _ _ hr]
    exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)

/-- In the prime-conditioned law, a singleton, a cross-coordinate pair,
and a diagonal correction each cost at most 3/(p-1)^2 in absolute value.
The parameter t is p-1. -/
theorem prime_local_errors {t : ℝ} (ht : 2≤t) :
    |(-1/t)/t| ≤ 3/t^2 ∧ |(-(t+2)/t)/t^2| ≤ 3/t^2 ∧
    |((t+1)-1/t)/t^2-1/t| ≤ 3/t^2 := by
  have h0 : 0<t := by linarith
  have h1 : 0≤1-1/t := sub_nonneg.mpr ((div_le_one h0).mpr (by linarith))
  have eq : ((t+1)-1/t)/t^2-1/t = (1-1/t)/t^2 := by field_simp; ring
  rw [eq,abs_div,abs_div,abs_div,abs_div,abs_div]
  simp only [abs_neg,abs_one,abs_of_pos h0,abs_of_pos (sq_pos_of_pos h0),
    abs_of_nonneg h1,abs_of_nonneg (show 0≤t+2 by linarith)]
  constructor
  · field_simp; nlinarith
  constructor
  · exact div_le_div_of_nonneg_right ((div_le_iff₀ h0).mpr (by linarith)) (sq_nonneg _)
  · exact div_le_div_of_nonneg_right (by linarith [one_div_pos.mpr h0]) (sq_nonneg _)

end Erdos287GapTheory.AffineSieve
