import Erdos287GapTheory.MaynardBridge

namespace Erdos287GapTheory.AffineSieve
open Finset

theorem coefficients_supported {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T P : ℕ} {y : (ι → ℕ) → ℝ} {d : ι → ℕ} (hn : coefficients T P y d ≠ 0) :
    d ∈ support T P := by
  classical
  obtain ⟨r,hr⟩ : ∃ r ∈ support T P, ∀ i, d i ∣ r i := by
    by_contra! h
    apply hn
    unfold coefficients
    have h0 : ((support T P).filter (fun r : ι → ℕ => ∀ i, d i ∣ r i)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro r hmem
      obtain ⟨hs,hh⟩ := mem_filter.mp hmem
      obtain ⟨i,hi⟩ := h r hs
      exact hi (hh i)
    simp [h0]
  obtain ⟨hrs,hdr⟩ := hr
  obtain ⟨hcoords,hT,hP,hsq⟩ := mem_filter.mp hrs
  have hprod := prod_dvd_prod_of_dvd (s := univ) d r (fun i _ => hdr i)
  have bounds (i : ι) := mem_Icc.mp ((Fintype.mem_piFinset.mp hcoords) i)
  have hrpos : 0 < ∏ i, r i := prod_pos fun i _ => (bounds i).1
  apply mem_filter.mpr
  refine ⟨Fintype.mem_piFinset.mpr (fun i => mem_Icc.mpr ⟨?_,?_⟩),
    (Nat.le_of_dvd hrpos hprod).trans hT,hP.of_dvd_left hprod,hsq.squarefree_of_dvd hprod⟩
  · exact Nat.pos_of_dvd_of_pos (hdr i) (bounds i).1
  · exact (Nat.le_of_dvd (bounds i).1 (hdr i)).trans (bounds i).2

/-- Exact product-space quadratic form. The prime-moment law is obtained
by taking each local sample space to be the allowed residues. -/
theorem product_gram {κ ι μ : Type*} [CommSemiring κ] [Fintype ι] [DecidableEq ι]
    {Ω : ι → Type*} [∀ i, Fintype (Ω i)] (S : Finset μ)
    (y : μ → κ) (f : μ → (i : ι) → Ω i → κ) :
    (∑ x : (i : ι) → Ω i, (∑ r ∈ S, y r * ∏ i, f r i (x i))^2) =
    ∑ r ∈ S, ∑ s ∈ S, (y r*y s)*∏ i, ∑ u, f r i u*f s i u := by
  classical
  simp_rw [pow_two,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  rw [Fintype.prod_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro x _
  rw [Finset.prod_mul_distrib]
  ring

/-- Centered local divisor weight for one forbidden root. -/
def centered {p : ℕ} (r x : Fin p) : ℚ := 1 - if x=r then (p:ℚ) else 0

theorem centered_gram {p : ℕ} (i j : Fin p) :
    (∑ x : Fin p, centered i x * centered j x) =
    if i=j then (p:ℚ)*(p-1) else -(p:ℚ) := by
  classical
  have expand (x : Fin p) : centered i x * centered j x =
      1 - (if x=i then (p:ℚ) else 0) - (if x=j then (p:ℚ) else 0) +
        (if x=i then (if i=j then (p:ℚ)^2 else 0) else 0) := by
    unfold centered
    split_ifs <;> simp_all <;> ring
  simp_rw [expand]
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib]
  by_cases h : i=j <;> simp [h] <;> ring

/-- The principal quadratic form at a single good prime, for arbitrarily many
coordinates. A residue cannot be a root of two distinct affine forms. -/
theorem centered_quadratic {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    (root : ι → Fin p) (h : Function.Injective root) (y : ι → ℚ) :
    (∑ x : Fin p, (∑ i, y i * centered (root i) x)^2) =
      ∑ i, ∑ j, (y i * y j) *
        (if i=j then (p:ℚ)*(p-1) else -(p:ℚ)) := by
  classical
  simp_rw [pow_two,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp_rw [show ∀ x, y i*centered (root i) x*(y j*centered (root j) x) =
    y i*y j*(centered (root i) x*centered (root j) x) by intro x; ring,← mul_sum]
  rw [centered_gram]
  simp only [h.eq_iff]

/-- Removing the m-th root gives the local law for the prime moment. When
neither of the other roots coincides with it, both centered factors there
equal one. The displayed sums are unnormalized. -/
theorem sifted_gram {p : ℕ} (m i j : Fin p) (hi : m ≠ i) (hj : m ≠ j) :
    (∑ x ∈ (univ.erase m), centered i x * centered j x) =
      (if i=j then (p:ℚ)*(p-1) else -(p:ℚ))-1 := by
  classical
  have h := sum_erase_add univ (fun x => centered i x * centered j x) (mem_univ m)
  rw [centered_gram] at h
  rw [show centered i m=1 by simp [centered,hi],show centered j m=1 by simp [centered,hj],one_mul] at h
  linarith

theorem sifted_single {p : ℕ} (m i : Fin p) (hi : m ≠ i) :
    (∑ x ∈ (univ.erase m), centered i x) = -1 := by
  classical
  have h := sum_erase_add univ (centered i) (mem_univ m)
  have total : ∑ x : Fin p, centered i x = 0 := by simp [centered,sum_sub_distrib]
  rw [total,show centered i m=1 by simp [centered,hi]] at h
  linarith

/-- Two nonzero diagonal data at the same good prime give an explicit
nonvanishing correction for every p, including primes above the whole
pre-sieve. This calculation applies with extra unit coordinates. -/
theorem two_root_mass {p : ℕ} {i j : Fin p} (hne : i≠j) (hp : 1<p) :
    (∑ x : Fin p, ((centered i x + centered j x)/((p:ℚ)-1))^2) / p =
      2/((p:ℚ)-1) - 2/((p:ℚ)-1)^2 := by
  have h0 : (p:ℚ)≠0 := by exact_mod_cast (by omega : p≠0)
  have h1 : (p:ℚ)-1≠0 := by
    have : (1:ℚ)<p := by exact_mod_cast hp
    linarith
  have split (x : Fin p) :
      ((centered i x+centered j x)/((p:ℚ)-1))^2 =
      (centered i x*centered i x+centered j x*centered j x+
       2*(centered i x*centered j x))/((p:ℚ)-1)^2 := by rw [div_pow]; congr 1; ring
  simp_rw [split]
  rw [← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    centered_gram i i,centered_gram j j,centered_gram i j,if_pos rfl,if_pos rfl,if_neg hne]
  field_simp
  ring

/-- The predicted limiting ratio for this particular ten-term polynomial. -/
theorem short_witness_ratio : (489/2000 : ℚ)*Maynard.Short.normJ/Maynard.Short.normI =
    17315140093904070712634492691541158269921297273120405127530226617 /
    17262705220071721348015896891960372398942728144651829831714756250 := by
  norm_num [Maynard.Short.normJ,Maynard.Short.normI]

/-- The certified excess is large enough for relative errors of one per
thousand in both moments with a common positive normalization. -/
theorem sign_of_relative_bounds {ι : Type*} [Fintype ι] {A : ι → ℕ}
    {N : ℕ} {w : ℕ → ℝ} {Z : ℝ} (hZ : 0<Z)
    (hu : S₁ N w ≤ Z*((1001/1000:ℝ)*(Maynard.Short.normI:ℝ)))
    (hl : Z*((999/1000:ℝ)*(489/2000)*(Maynard.Short.normJ:ℝ)) ≤ S₂ N A w) :
    S₁ N w < S₂ N A w := by
  have hR : (1001/1000 : ℝ)*(Maynard.Short.normI:ℝ) <
      (999/1000 : ℝ)*(489/2000)*(Maynard.Short.normJ:ℝ) := by
    norm_num [Maynard.Short.normI, Maynard.Short.normJ]
  exact lt_of_le_of_lt hu ((mul_lt_mul_of_pos_left hR hZ).trans_le hl)

namespace CollisionExample
abbrev tuple := Fin 2 → ℕ
def onePair : tuple := ![1,1]
def leftPair : tuple := ![5,1]
def rightPair : tuple := ![1,5]
def tuples : Finset tuple := {onePair,leftPair,rightPair}
def data (r : tuple) : ℚ := if r=onePair then 0 else 1
def coefficient (d : tuple) : ℚ :=
  (∏ i, ((ArithmeticFunction.moebius (d i):ℤ):ℚ)*(d i:ℚ)) *
  ∑ r ∈ tuples.filter (fun r => ∀ i, d i ∣ r i), data r / ∏ i, ((r i).totient:ℚ)
def lcms (d e : tuple) (i : Fin 2) := Nat.lcm (d i) (e i)
def restricted : ℚ := ∑ d ∈ tuples, ∑ e ∈ tuples,
  if (lcms d e 0).Coprime (lcms d e 1) then
    coefficient d * coefficient e / ∏ i, (lcms d e i:ℚ) else 0
def diagonal : ℚ := ∑ r ∈ tuples, (data r)^2 / ∏ i, ((r i).totient:ℚ)

theorem permitted_tuples : tuples = support (ι := Fin 2) 5 6 := by decide +kernel
theorem restricted_ne_diagonal : restricted=3/8 ∧ diagonal=1/2 ∧ restricted≠diagonal := by
  decide +kernel
end CollisionExample

end Erdos287GapTheory.AffineSieve
