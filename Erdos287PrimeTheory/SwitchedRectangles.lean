import Erdos287PrimeTheory.SwitchedTransfer

/-! Large-conductor contribution of a rectangular block of switched factors.
The prime products and the third prime can both vary inside the character sum. -/

open Finset OAI.LargePrimeGaps
open scoped Classical
namespace Erdos287PrimeTheory.Chen
noncomputable section

def sortedPrimeProducts (A B : Finset ℕ) : Finset ℕ :=
  ((((A.filter Nat.Prime) ×ˢ (B.filter Nat.Prime)).filter
    fun v => v.1 ≤ v.2).image fun v => v.1*v.2)

theorem sorted_product_injective {r s u v : ℕ} (hr : r.Prime) (_hs : s.Prime) (hu : u.Prime)
    (hv : v.Prime) (hrs : r ≤ s) (huv : u ≤ v) (he : r*s=u*v) : r=u ∧ s=v := by
  have h : r ∣ u*v := he ▸ dvd_mul_right r s
  rcases hr.dvd_mul.mp h with h | h
  · have e := ((Nat.dvd_prime hu).mp h).resolve_left hr.ne_one
    subst u
    exact ⟨rfl,Nat.eq_of_mul_eq_mul_left hr.pos he⟩
  · have e := ((Nat.dvd_prime hv).mp h).resolve_left hr.ne_one
    subst v
    rw [Nat.mul_comm u r] at he
    have e := Nat.eq_of_mul_eq_mul_left hr.pos he
    omega

def blockMask (M : ℕ) (A : Finset ℕ) (m : Fin M) : ℂ := if m.val ∈ A then 1 else 0

/-- The exact orthogonality formula for a switched rectangular factor block. The
class may vary with the modulus, as it does for c=2j−1 at modulus 4j. -/
theorem rectangle_orthogonality {q c M K : ℕ} (hq : 0 < q) (hc : c < q)
    (hcop : c.Coprime q) (a : Fin M → ℂ) (b : Fin K → ℂ) :
    (∑ χ : DirichletCharacter ℂ q, χ ((c:ZMod q)⁻¹) *
      (sequenceCharacterSum a χ * sequenceCharacterSum b χ)) =
    q.totient * ∑ m : Fin M, ∑ n : Fin K,
      if ((m:ℕ)*(n:ℕ))%q=c then a m*b n else 0 := by
  letI : NeZero q := ⟨hq.ne'⟩
  have hu := (ZMod.isUnit_iff_coprime c q).mpr hcop
  have eq (k : ℕ) : (c:ZMod q) = (k:ZMod q) ↔ k%q=c := by
    rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt hc]
    exact eq_comm
  have expand (χ : DirichletCharacter ℂ q) : χ ((c:ZMod q)⁻¹) *
      (sequenceCharacterSum a χ * sequenceCharacterSum b χ) =
      ∑ m : Fin M, ∑ n : Fin K, (χ ((c:ZMod q)⁻¹) * χ (((m:ℕ)*(n:ℕ):ℕ):ZMod q))*(a m*b n) := by
    simp only [sequenceCharacterSum,Finset.sum_mul,Finset.mul_sum,Nat.cast_mul,map_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro m _
    apply Finset.sum_congr rfl
    intro n _
    ring
  simp_rw [expand]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  rw [← Finset.sum_mul,DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu]
  simp only [eq]
  split_ifs <;> simp


def conductorBlock (R M K : ℕ) (A B : Finset ℕ) : ℝ :=
  ∑ q : Fin (2*R), if R < q.val+1 then
    (1:ℝ)/(q.val+1).totient * ∑ χ ∈ (Finset.univ :
      Finset (DirichletCharacter ℂ (q.val+1))).filter (fun χ => χ.IsPrimitive),
      ‖sequenceCharacterSum (blockMask M A) χ * sequenceCharacterSum (blockMask K B) χ‖ else 0

/-- Primitive, nonprincipal-by-conductor terms on one dyadic rectangle, with
the character-orthogonality weight 1/φ(q) on R<q≤2R. -/
theorem rectangular_character_bound (R M K : ℕ) (hR : 0 < R) (A B : Finset ℕ)
    {X T : ℝ} (hX : 0 ≤ X) (hT : 0 < T) (hMK : (M:ℝ)*K ≤ 4*X)
    (hMT : (M:ℝ)*T ≤ 4*X) (hKT : (K:ℝ)*T ≤ 4*X) :
    let Z := ((2*R : ℕ):ℝ)^2*(harmonic ((2*R)^2):ℝ)
    conductorBlock R M K A B ≤ (4*X + Real.sqrt Z*(8*X/Real.sqrt T) + Z*(2*Real.sqrt X))/R := by
  intro Z
  have rp : (0:ℝ) < R := by exact_mod_cast hR
  let a := blockMask M A
  let b := blockMask K B
  let f (q : Fin (2*R)) (χ : DirichletCharacter ℂ (q.val+1)) : ℝ :=
    ‖sequenceCharacterSum a χ * sequenceCharacterSum b χ‖
  have bounded (L : ℕ) (S : Finset ℕ) : sequenceSize (blockMask L S) ≤ Real.sqrt L := by
    simpa using sequenceSize_le_of_norm_le (blockMask L S) (show (0:ℝ) ≤ 1 by norm_num)
      (fun j => by unfold blockMask; split_ifs <;> simp)
  have first : (R:ℝ)*conductorBlock R M K A B ≤ primitiveCharacterMean (2*R) f := by
    unfold conductorBlock primitiveCharacterMean
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro q _
    let S := ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ (q.val+1))).filter
      (fun χ => χ.IsPrimitive), f q χ
    have sp : 0 ≤ S := Finset.sum_nonneg (fun χ _ => norm_nonneg _)
    change (R:ℝ)*(if R < q.val+1 then 1/(q.val+1).totient*S else 0) ≤
      ((q.val+1:ℕ):ℝ)/(q.val+1).totient*S
    split_ifs with h
    · rw [← mul_assoc,← div_eq_mul_one_div]
      apply mul_le_mul_of_nonneg_right _ sp
      exact div_le_div_of_nonneg_right (by exact_mod_cast h.le) (Nat.cast_nonneg _)
    · rw [mul_zero]; exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) sp
  have raw := bilinear_primitive_mean_le (2*R) M K a b
  change primitiveCharacterMean (2*R) f ≤ sieveBilinearConstant (2*R) M K*sequenceSize a*sequenceSize b at raw
  have replaceSizes : sieveBilinearConstant (2*R) M K*sequenceSize a*sequenceSize b ≤
      sieveBilinearConstant (2*R) M K*Real.sqrt M*Real.sqrt K := by
    apply mul_le_mul _ (bounded K B) (sequenceSize_nonneg b)
      (mul_nonneg (sieveBilinearConstant_nonneg ..) (Real.sqrt_nonneg _))
    exact mul_le_mul_of_nonneg_left (bounded M A) (sieveBilinearConstant_nonneg ..)
  have hz : 0 ≤ Z := by
    apply mul_nonneg (sq_nonneg _)
    exact_mod_cast (harmonic_pos (n:=(2*R)^2) (by positivity)).le
  have hm := sqrt_bilinear_hyperbolic_bound (Nat.cast_nonneg M) (Nat.cast_nonneg K)
    hX hT hz hMK hMT hKT
  apply (le_div_iff₀ rp).mpr
  rw [mul_comm]
  exact first.trans (raw.trans (replaceSizes.trans hm))

/-- A power of a logarithm can be substituted for S. The third hypothesis allows
the largest conductor to approach sqrt(X) up to logarithmic factors. -/
theorem rectangular_conductor_saving (R M K : ℕ) (hR : 0 < R) (A B : Finset ℕ)
    {X T L S : ℝ} (hX : 0 ≤ X) (hT : 0 < T) (hL : 1 ≤ L) (hS : 0 < S)
    (hMK : (M:ℝ)*K ≤ 4*X) (hMT : (M:ℝ)*T ≤ 4*X) (hKT : (K:ℝ)*T ≤ 4*X)
    (hH : (harmonic ((2*R)^2):ℝ) ≤ L) (hsmall : S ≤ R)
    (hbalanced : S*L ≤ Real.sqrt T) (hlarge : (R:ℝ)*S*L ≤ Real.sqrt X) :
    conductorBlock R M K A B ≤ 28*X/S := by
  let H := (harmonic ((2*R)^2):ℝ)
  have rp : (0:ℝ) < R := by exact_mod_cast hR
  have sp := Real.sqrt_pos.mpr hT
  have H0 : 0 ≤ H := by dsimp [H]; exact_mod_cast (harmonic_pos (n:=(2*R)^2) (by positivity)).le
  have sqrtH : Real.sqrt H ≤ L := by
    nlinarith [Real.sq_sqrt H0,show H ≤ L from hH, Real.sqrt_nonneg H,
      mul_nonneg (sub_nonneg.mpr hL) (show 0 ≤ L by linarith)]
  have raw := rectangular_character_bound R M K hR A B hX hT hMK hMT hKT
  change _ ≤ (4*X + Real.sqrt (((2*R:ℕ):ℝ)^2*H)*(8*X/Real.sqrt T) +
    (((2*R:ℕ):ℝ)^2*H)*(2*Real.sqrt X))/R at raw
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)] at raw
  push_cast at raw
  have one : 4*X/R ≤ 4*X/S := div_le_div_of_nonneg_left (by positivity) hS hsmall
  have two : 16*Real.sqrt H*X/Real.sqrt T ≤ 16*X/S := by
    apply (div_le_div_iff₀ sp hS).mpr
    have h := (mul_le_mul_of_nonneg_left sqrtH hS.le).trans hbalanced
    nlinarith only [mul_le_mul_of_nonneg_right h hX]
  have three : 8*(R:ℝ)*H*Real.sqrt X ≤ 8*X/S := by
    apply (le_div_iff₀ hS).mpr
    have hs := (mul_le_mul_of_nonneg_left (show H ≤ L from hH)
      (mul_nonneg rp.le hS.le)).trans hlarge
    nlinarith only [mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg X),Real.sq_sqrt hX]
  apply raw.trans
  calc
    _ = 4*X/R + 16*Real.sqrt H*X/Real.sqrt T + 8*(R:ℝ)*H*Real.sqrt X := by
      field_simp [rp.ne',sp.ne']; ring
    _ ≤ 4*X/S + 16*X/S + 8*X/S := add_le_add (add_le_add one two) three
    _ = _ := by ring


end
end Erdos287PrimeTheory.Chen
