import Erdos287.Scheme12Projection
import Erdos287.Scheme13BasicRows

/-! A finite change of variables for the Maynard coefficients.
Expanding ∏ dᵢ by Gauss's totient identity removes the factor ∏ dᵢ/φ(dᵢ).
The image is cut out by the original simplex, including its local restrictions. -/
namespace Erdos287.Scheme13DivisorTransform
open Finset Erdos287GapTheory.AffineSieve LocalModel
open Scheme12Projection (supported_divisor)
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P T : ℕ} {d u r s : ι → ℕ}

def mass (r : ι → ℕ) : ℝ := ∏ i, ((r i).totient : ℝ)⁻¹

def divisors (d : ι → ℕ) := Fintype.piFinset fun i => (d i).divisors

def meet (d : ι → ℕ) (T P : ℕ) :=
  (support T P).filter (fun u => lcms d u ∈ support T P)

def pairs (d : ι → ℕ) (T P : ℕ) :=
  ((support T P).filter (fun r => ∀ i, d i ∣ r i)) ×ˢ divisors d

def divOut (v : (ι → ℕ) × (ι → ℕ)) : ι → ℕ := fun i => v.1 i / v.2 i

lemma gauss (d : ι → ℕ) :
    ∑ s ∈ divisors d, ∏ i, ((s i).totient:ℝ) = ∏ i, (d i:ℝ) := by
  unfold divisors
  rw [← prod_univ_sum (fun i => (d i).divisors) (fun (_:ι) (n:ℕ) => (n.totient:ℝ))]
  refine prod_congr rfl fun i _ => ?_
  exact_mod_cast Nat.sum_totient (d i)

lemma scalar {d r s : ℕ} (hr : Squarefree r) (hdr : d ∣ r) (hs : s ∣ d) :
    Nat.lcm d (r/s) = r ∧ ((r/s).totient:ℝ)⁻¹ = s.totient * (r.totient:ℝ)⁻¹ := by
  have eq := Nat.mul_div_cancel' (hs.trans hdr)
  have hcop : s.Coprime (r/s) := Nat.coprime_of_squarefree_mul (by rwa [eq])
  have v : r/s ∣ r := (dvd_mul_left (r/s) s).trans (dvd_of_eq eq)
  constructor
  · apply Nat.dvd_antisymm (Nat.lcm_dvd hdr v)
    have z := hcop.mul_dvd_of_dvd_of_dvd (hs.trans (Nat.dvd_lcm_left d (r/s)))
      (Nat.dvd_lcm_right d (r/s))
    rwa [eq] at z
  · have z : r.totient = s.totient*(r/s).totient := by rw [← Nat.totient_mul hcop,eq]
    have h₁ : (0:ℝ) < s.totient := by
      exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_dvd_of_pos (hs.trans hdr)
        (Nat.pos_of_ne_zero hr.ne_zero))
    rw [z,Nat.cast_mul,mul_inv]
    field_simp

lemma data (h : (r,s) ∈ pairs d T P) :
    divOut (r,s) ∈ meet d T P ∧ lcms d (divOut (r,s)) = r ∧
    mass (divOut (r,s)) = (∏ i, ((s i).totient:ℝ)) * mass r := by
  obtain ⟨h₁,h₂⟩ := mem_product.mp h
  obtain ⟨hr,hv⟩ := mem_filter.mp h₁
  have a (i : ι) := (Nat.mem_divisors.mp (Fintype.mem_piFinset.mp h₂ i)).1
  have b (i : ι) := scalar (supported_factors hr i).1 (hv i) (a i)
  have c : lcms d (divOut (r,s)) = r := funext fun i => (b i).1
  have sub : divOut (r,s) ∈ support T P := supported_divisor hr fun i => by
    have eq := Nat.mul_div_cancel' ((a i).trans (hv i))
    exact eq ▸ dvd_mul_left _ _
  refine ⟨mem_filter.mpr ⟨sub,c.symm ▸ hr⟩,c,?_⟩
  unfold mass
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun i _ => (b i).2

lemma inj (d : ι → ℕ) (T P : ℕ) : Set.InjOn (divOut (ι:=ι)) ↑(pairs d T P) := by
  rintro ⟨r,s⟩ hr ⟨r',s'⟩ hr' eq
  have f := (data hr).2.1
  rw [eq, (data hr').2.1] at f
  subst r'
  have z := (data hr).1
  have a (s : ι → ℕ) (h : (r,s) ∈ pairs d T P) (i : ι) : s i * divOut (r,s) i = r i :=
    Nat.mul_div_cancel' (((Nat.mem_divisors.mp (Fintype.mem_piFinset.mp
      (mem_product.mp h).2 i)).1).trans ((mem_filter.mp (mem_product.mp h).1).2 i))
  congr 1
  funext i
  have p := (mem_Icc.mp (Fintype.mem_piFinset.mp (mem_filter.mp (mem_filter.mp z).1).1 i)).1
  apply Nat.eq_of_mul_eq_mul_right p
  rw [a s hr,eq,a s' hr']


lemma preimage (hd : d ∈ support T P) (h : u ∈ meet d T P) :
    ∃ v ∈ pairs d T P, divOut v = u := by
  let r := lcms d u
  let s := fun i => r i / u i
  obtain ⟨hu,hr⟩ := mem_filter.mp h
  have uq (i) : 0 < u i := Nat.pos_of_ne_zero (supported_factors hu i).1.ne_zero
  have eq (i) : u i * s i = r i := Nat.mul_div_cancel' (Nat.dvd_lcm_right _ _)
  have dv (i) : s i ∣ d i := by
    apply Nat.dvd_of_mul_dvd_mul_left (uq i)
    rw [eq,Nat.mul_comm (u i)]
    exact Nat.lcm_dvd_mul _ _
  refine ⟨(r,s),mem_product.mpr ⟨mem_filter.mpr ⟨hr,fun i => Nat.dvd_lcm_left _ _⟩,
    Fintype.mem_piFinset.mpr fun i => Nat.mem_divisors.mpr
      ⟨dv i,(supported_factors hd i).1.ne_zero⟩⟩,?_⟩
  funext i
  exact Nat.div_eq_of_eq_mul_left (Nat.pos_of_dvd_of_pos (dv i)
    (Nat.pos_of_ne_zero (supported_factors hd i).1.ne_zero)) (eq i).symm

theorem transform (hd : d ∈ support T P) (y : (ι → ℕ) → ℝ) :
    coefficients T P y d =
    (∏ i, ((ArithmeticFunction.moebius (d i):ℤ):ℝ)) *
      ∑ u ∈ meet d T P, y (lcms d u) * mass u := by
  have id : (∑ v ∈ pairs d T P, y v.1 * ((∏ i, ((v.2 i).totient:ℝ)) * mass v.1)) =
      ∑ u ∈ meet d T P, y (lcms d u) * mass u := by
    apply sum_bij (fun v _ => divOut v)
    · rintro ⟨r,s⟩ h
      exact (data h).1
    · intro a ha b hb e
      exact inj d T P ha hb e
    · intro x h
      obtain ⟨v,hv,e⟩ := preimage hd h
      exact ⟨v,hv,e⟩
    · rintro ⟨r,s⟩ h
      rw [(data h).2.1, (data h).2.2]
  rw [← id,coefficients,prod_mul_distrib,mul_assoc]
  congr 1
  unfold pairs
  rw [sum_product,mul_sum]
  refine sum_congr rfl fun r _ => ?_
  simp only [← Finset.mul_sum, ← Finset.sum_mul,gauss,Nat.cast_prod,mass,prod_inv_distrib]
  ring

omit [DecidableEq ι] in
lemma mass_nonneg (u : ι → ℕ) : 0 ≤ mass u := prod_nonneg fun _ _ => by positivity

theorem simplex_bound {y : (ι → ℕ) → ℝ} (hd : d ∈ support T P) {B : ℝ}
    (hb : 0 ≤ B) (hy : ∀ r ∈ support T P, |y r| ≤ B) :
    |coefficients T P y d| ≤ B * ∑ u ∈ support (ι:=ι) T P, mass u := by
  have hmu (i : ι) : |((ArithmeticFunction.moebius (d i):ℤ):ℝ)| = 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree (supported_factors hd i).1
  rw [transform hd y,abs_mul,Finset.abs_prod]
  simp only [hmu,prod_const_one,one_mul]
  refine (abs_sum_le_sum_abs ..).trans ?_
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show meet d T P ⊆ support T P from filter_subset _ _)
    (fun u _ _ => mul_nonneg hb (mass_nonneg u)))
  refine sum_le_sum fun u hu => ?_
  rw [abs_mul,abs_of_nonneg (mass_nonneg u)]
  exact mul_le_mul_of_nonneg_right (hy _ (mem_filter.mp hu).2) (mass_nonneg u)

theorem box_bound (ι : Type*) [Fintype ι] [DecidableEq ι] {N : ℕ} (h : T ≤ N) (P : ℕ) :
    ∑ u ∈ support (ι:=ι) T P, mass u ≤ (sieveMass P N)^Fintype.card ι := by
  let box := Fintype.piFinset fun _ : ι => sieveAtoms P N
  have sub : support (ι:=ι) T P ⊆ box := by
    intro r hr
    apply Fintype.mem_piFinset.mpr
    intro i
    have hi := mem_Icc.mp (Fintype.mem_piFinset.mp (mem_filter.mp hr).1 i)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hi.1,by simpa using hi.2.trans h⟩,
      (supported_factors hr i).1,
      (mem_filter.mp hr).2.2.1.symm.of_dvd_right (dvd_prod_of_mem r (mem_univ i))⟩
  refine (sum_le_sum_of_subset_of_nonneg sub (fun u _ _ => mass_nonneg u)).trans_eq ?_
  dsimp only [box,mass]
  rw [← prod_univ_sum (fun _ : ι => sieveAtoms P N) (fun (_ : ι) (n : ℕ) => (n.totient:ℝ)⁻¹)]
  simp [sieveAtoms,sieveMass]

theorem unit_bound {y : (ι → ℕ) → ℝ} (hd : d ∈ support T P) {N : ℕ}
    (h : T ≤ N) (hy : ∀ r ∈ support T P, |y r| ≤ 1) :
    |coefficients T P y d| ≤ (sieveMass P N)^Fintype.card ι := by
  exact (simplex_bound hd zero_le_one hy).trans (by rw [one_mul]; exact box_bound ι h P)

theorem abs_transform {y : (ι → ℕ) → ℝ} (hd : d ∈ support T P)
    (hy : Scheme12Deletion.Decreasing y T P) :
    |coefficients T P y d| = ∑ u ∈ meet d T P, y (lcms d u) * mass u := by
  have hmu (i : ι) : |((ArithmeticFunction.moebius (d i):ℤ):ℝ)| = 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree (supported_factors hd i).1
  rw [transform hd y,abs_mul,Finset.abs_prod]
  simp only [hmu,prod_const_one,one_mul]
  exact abs_of_nonneg (sum_nonneg fun v hv =>
    mul_nonneg (hy.1 _ (mem_filter.mp hv).2) (mass_nonneg v))

theorem antitone {y : (ι → ℕ) → ℝ} (hd : d ∈ support T P)
    (hy : Scheme12Deletion.Decreasing y T P) (hv : ∀ i, u i ∣ d i) :
    |coefficients T P y d| ≤ |coefficients T P y u| := by
  have div (v : ι → ℕ) (i) : lcms u v i ∣ lcms d v i := Nat.lcm_dvd
    ((hv i).trans (Nat.dvd_lcm_left _ _)) (Nat.dvd_lcm_right _ _)
  have incl : meet d T P ⊆ meet u T P := fun v h => mem_filter.mpr
    ⟨(mem_filter.mp h).1, supported_divisor (mem_filter.mp h).2 (div v)⟩
  rw [abs_transform hd hy, abs_transform (supported_divisor hd hv) hy]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg incl fun v h _ =>
    mul_nonneg (hy.1 _ (mem_filter.mp h).2) (mass_nonneg v))
  exact sum_le_sum fun v h => mul_le_mul_of_nonneg_right
    (hy.2 _ (mem_filter.mp h).2 _ (mem_filter.mp (incl h)).2 (div v)) (mass_nonneg v)

end
end Erdos287.Scheme13DivisorTransform
