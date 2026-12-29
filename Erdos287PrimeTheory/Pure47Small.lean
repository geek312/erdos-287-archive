import Erdos287PrimeTheory.Pure47Characters
import Erdos287PrimeTheory.DirectionOne.Principal
import Erdos287PrimeTheory.DirectionOne.Small

/-! Small conductors for the rough ordered row sequence. -/
open Finset Filter Real OAI.LargePrimeGaps Erdos287PrimeTheory.Chen
open scoped Classical Topology
namespace Erdos287PrimeTheory.Pure47
noncomputable section

/-- Scaling the ambient parameter makes the usual cube-root interval estimate
available at the lower endpoint X^(3/11). -/
private theorem quarter_prime_interval (K A : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℝ in atTop, ∀ (d : ℕ) (χ : DirichletCharacter ℂ d) (l u : ℝ),
      0<d → χ.IsPrimitive → (d:ℝ)≤(log X)^K → X^(3/11:ℝ)≤l → l≤u → u≤X^(3/4:ℝ) →
      ‖(∑ v ∈ (Ico ⌈l⌉₊ ⌈u⌉₊).filter Nat.Prime, χ (v:ZMod d)) -
        (if χ=1 then ((∫ t in l..u, 1/log t : ℝ):ℂ) else 0)‖ ≤ C*u/(log X)^A := by
  obtain ⟨C,hC,H⟩ := small_prime_character_interval (2*K) A
  refine ⟨C*(4/3)^A,by positivity,?_⟩
  filter_upwards [(tendsto_rpow_atTop (by norm_num : (0:ℝ)<3/4)).eventually H,
    Real.tendsto_log_atTop.eventually_ge_atTop 2,eventually_gt_atTop (1:ℝ)]
    with X h hL hx d χ l u hd hχ hcond hl hmid hu
  have xp : 0<X := by linarith
  have logeq := Real.log_rpow xp (3/4:ℝ)
  have lc : log X ≤ (log (X^(3/4:ℝ)))^2 := by
    rw [logeq]
    nlinarith only [hL,sq_nonneg (log X-2)]
  have cond : (d:ℝ)≤(log (X^(3/4:ℝ)))^(2*K) := by
    rw [pow_mul]
    exact hcond.trans (pow_le_pow_left₀ (by linarith) lc K)
  have bound := h d χ l u hd hχ cond (by
    rw [←Real.rpow_mul xp.le,show (3/4:ℝ)*(1/3)=1/4 by norm_num]
    exact (Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num : (1/4:ℝ)≤3/11)).trans hl) hmid hu
  apply bound.trans_eq
  rw [logeq,mul_pow]
  field_simp [show log X≠0 by linarith]
  rw [mul_assoc,←mul_pow]
  norm_num

private theorem rough_endpoint_sizes {N : ℕ} {a : ℕ × ℕ} (hx : 1≤windowX N) (h : a ∈ rows N) :
    (windowX N)^(3/11:ℝ) ≤ rowLo N a ∧ rowLo N a ≤ rowHi N a ∧ rowHi N a ≤ (windowX N)^(3/4:ℝ) := by
  obtain ⟨r,s⟩ := a
  obtain ⟨_,_,hr,_,hs,_,hc,hrs,hcap⟩ := mem_rows.mp h
  have ap : 0<(r:ℝ)*s := by exact_mod_cast Nat.mul_pos hr.pos hs.pos
  have hs' : (s:ℝ) ≤ windowX N/((r:ℝ)*s) := by
    apply (le_div_iff₀ ap).mpr
    have hd : (r:ℝ)*s^2 < windowX N := by dsimp [windowX]; exact_mod_cast hcap
    linarith only [hd]
  have ac : (windowX N)^(1/4:ℝ) ≤ (r:ℝ)*s := by
    apply (Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (1/4:ℝ)≤3/11)).trans
    exact hc.le.trans (by exact_mod_cast Nat.le_mul_of_pos_right r hs.pos)
  refine ⟨(hc.le.trans (by exact_mod_cast hrs)).trans (le_max_left ..),
    max_le hs' (div_le_div_of_nonneg_right (show (N:ℝ)≤windowX N by dsimp [windowX]; linarith [Nat.cast_nonneg (α:=ℝ) N]) ap.le),?_⟩
  apply (div_le_iff₀ ap).mpr
  calc
    _ = (windowX N)^(3/4:ℝ)*(windowX N)^(1/4:ℝ) := by
      rw [← Real.rpow_add (by linarith : 0<windowX N),show (3/4:ℝ)+1/4=1 by norm_num,Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left ac (Real.rpow_nonneg (by linarith) _)

/-- Each eligible product is a different positive integer at most 2N. -/
private theorem rough_reciprocal_products (N : ℕ) :
    (∑ a ∈ rows N, 1/((a.1:ℝ)*a.2)) ≤ (harmonic (2*N):ℝ) := by
  let f (a : ℕ × ℕ) := a.1*a.2
  have incl : (rows N).image f ⊆ Icc 1 (2*N) := by
    intro n hn
    obtain ⟨⟨r,s⟩,ha,rfl⟩ := mem_image.mp hn
    obtain ⟨_,_,hr,_,hs,_,_,_,h⟩ := mem_rows.mp ha
    have hle : s ≤ s^2 := by nlinarith [hs.two_le]
    exact mem_Icc.mpr ⟨Nat.mul_pos hr.pos hs.pos,(Nat.mul_le_mul_left r hle).trans h.le⟩
  calc
    _ = ∑ n ∈ (rows N).image f, 1/(n:ℝ) := by
      rw [sum_image (row_product_injective N)]
      simp
    _ ≤ ∑ n ∈ Icc 1 (2*N), 1/(n:ℝ) :=
      sum_le_sum_of_subset_of_nonneg incl (fun _ _ _ => by positivity)
    _ = _ := by simp [harmonic_eq_sum_Icc,one_div]

private theorem rough_sum_rowHi (N : ℕ) :
    (∑ a ∈ rows N, rowHi N a) ≤ windowX N*(harmonic (2*N):ℝ) := by
  simpa [rowHi,div_eq_mul_inv,Finset.mul_sum] using
    mul_le_mul_of_nonneg_left (rough_reciprocal_products N) (show 0≤windowX N by positivity)

/-- The logarithmic loss for removing the prime divisors of the cofactor is
smaller than one unweighted row error at any fixed logarithmic exponent. -/
theorem rough_mask_cost (A : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ u : ℝ, X^(3/11:ℝ) ≤ u → 2*Real.log X ≤ u/(Real.log X)^A := by
  have tiny := (isLittleO_log_rpow_rpow_atTop ((A+1:ℕ):ℝ) (by norm_num : (0:ℝ)<3/11)).bound
    (show (0:ℝ)<1/2 by norm_num)
  filter_upwards [tiny,eventually_gt_atTop (1:ℝ)] with X h hX
  intro u hu
  have L := Real.log_pos hX
  have h' : (Real.log X)^(A+1) ≤ (1/2:ℝ)*X^(3/11:ℝ) := by
    simpa only [Real.rpow_natCast,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg L.le _),
      abs_of_nonneg (Real.rpow_nonneg (by linarith : 0≤X) _)] using h
  rw [pow_succ] at h'
  apply (le_div_iff₀ (pow_pos L A)).mpr
  nlinarith only [h',hu]
theorem rough_rowPrimes_eq_real {N : ℕ} {a : ℕ × ℕ} (h : a ∈ rows N) :
    rowPrimes N a = (Ico ⌈rowLo N a⌉₊ ⌈rowHi N a⌉₊).filter Nat.Prime := by
  rcases a with ⟨r,s⟩
  obtain ⟨_,_,hr,_,hs,_⟩ := mem_rows.mp h
  have ha : 0 < (r:ℝ)*s := by exact_mod_cast Nat.mul_pos hr.pos hs.pos
  ext t
  have ht := Nat.le_mul_of_pos_left t (Nat.mul_pos hr.pos hs.pos)
  simp only [rowPrimes,mem_filter,mem_range,mem_Ico,Nat.ceil_le,Nat.lt_ceil,
    rowLo,rowHi,windowX,max_le_iff,div_le_iff₀ ha,lt_div_iff₀ ha]
  rw [mul_comm (t:ℝ)]
  norm_cast
  constructor
  · tauto
  · intro h; exact ⟨lt_of_le_of_lt ht h.1.2,h.2,h.1.1.1,h.1.1.2,h.1.2⟩

theorem rough_row_errors (K A : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop, ∀ (m d : ℕ) (χ : DirichletCharacter ℂ d),
      0 < m → (m:ℝ)≤windowX N → 0<d → χ.IsPrimitive → (d:ℝ)≤(Real.log (windowX N))^K →
      ∑ a ∈ rows N, rowCharacterError N m χ a ≤ C*windowX N/(Real.log (windowX N))^A := by
  obtain ⟨C,hC,hrow⟩ := quarter_prime_interval K (A+1)
  have xinf : Tendsto windowX atTop atTop :=
    (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop (by norm_num)
  refine ⟨2*(1+C),by positivity,?_⟩
  filter_upwards [xinf.eventually hrow,xinf.eventually (rough_mask_cost (A+1)),
    (Real.tendsto_log_atTop.comp xinf).eventually_ge_atTop 1,xinf.eventually_ge_atTop 1] with N H cost loglarge xlarge
  intro m d χ hm hmX hd hp hdX
  let X := windowX N
  let L := Real.log X
  change 1 ≤ L at loglarge
  have lp : 0 < L := by linarith
  have step (a : ℕ × ℕ) (ha : a ∈ rows N) :
      rowCharacterError N m χ a ≤ (1+C)*rowHi N a/L^(A+1) := by
    obtain ⟨hl,he,hu⟩ := rough_endpoint_sizes xlarge ha
    have unmask := H d χ _ _ hd hp hdX hl he hu
    rw [← rough_rowPrimes_eq_real ha] at unmask
    have diff := masked_prime_sum_cost m hm (rowPrimes N a) (fun v hv => (mem_filter.mp hv).2.1) χ
    have logle := Real.log_le_log (by exact_mod_cast hm) hmX
    have pay := cost _ (hl.trans he)
    have target : 2*clippedLiRow N a = ∫ t in rowLo N a..rowHi N a, 1/log t := by
      unfold clippedLiRow rowLo rowHi; ring
    unfold rowCharacterError
    rw [target]
    rw [← dist_eq_norm] at diff unmask ⊢
    apply (dist_triangle _ _ _).trans ((add_le_add diff unmask).trans ?_)
    have bnd := (mul_le_mul_of_nonneg_left logle (by norm_num : (0:ℝ)≤2)).trans pay
    apply (add_le_add bnd le_rfl).trans_eq
    dsimp [X,L]; ring
  apply (sum_le_sum step).trans
  have s := rough_sum_rowHi N
  have Hlog : (harmonic (2*N):ℝ) ≤ 2*L := by
    have z : 1 ≤ log ((2*N : ℕ):ℝ) := by simpa [L,X,windowX] using loglarge
    simpa [L,X,windowX] using (harmonic_le_twice_log le_rfl z)
  calc
    _ = ((1+C)*(∑ a ∈ rows N, rowHi N a))/L^(A+1) := by rw [← sum_div,← Finset.mul_sum]
    _ ≤ (1+C)*(X*(2*L))/L^(A+1) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact s.trans (mul_le_mul_of_nonneg_left Hlog (by positivity))
    _ = _ := by change _ = 2*(1+C)*X/L^A; rw [pow_succ]; field_simp <;> ring

theorem rough_norm_le_errors {N m d : ℕ} (χ : DirichletCharacter ℂ d) (hn : χ ≠ 1) :
    ‖rowCharacterSum N m χ‖ ≤ ∑ a ∈ rows N, rowCharacterError N m χ a := by
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro a _
  unfold rowCharacterError
  rw [if_neg hn,sub_zero]
  split_ifs
  · rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
  · simp

private theorem mod_one_value (n : ℕ) : (1 : DirichletCharacter ℂ 1) (n:ZMod 1) = 1 := by
  rw [Subsingleton.elim (n:ZMod 1) 1,map_one]

private theorem principal_row_error (N q : ℕ) (a : ℕ × ℕ) :
    |(((rowPrimes N a).filter (fun v => v.Coprime q)).card : ℝ) - 2*clippedLiRow N a| =
      rowCharacterError N q (1 : DirichletCharacter ℂ 1) a := by
  unfold rowCharacterError
  simp only [mod_one_value,if_true,← Finset.sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [← Complex.ofReal_natCast,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]

private theorem row_coprime {N : ℕ} {a : ℕ × ℕ} (ha : a ∈ rows N) (j : ℕ) :
    (a.1*a.2).Coprime (4*j) ↔ (a.1*a.2).Coprime j := by
  obtain ⟨r,s⟩ := a
  obtain ⟨_,_,_,hr,_,hs,_⟩ := mem_rows.mp ha
  have hodd : Odd (r*s) := hr.mul hs
  have h4 : (r*s).Coprime 4 := (Nat.coprime_two_right.mpr hodd).pow_right 2
  exact Nat.coprime_mul_iff_right.trans (and_iff_right h4)

theorem principal_deviation47 {N j : ℕ} (hj : Odd j) :
    |rowPrincipalMass N (4*j)/(4*j).totient - coprimeRowModel (rows N) (clippedLiRow N) j| ≤
      (∑ a ∈ rows N, rowCharacterError N (4*j) (1 : DirichletCharacter ℂ 1) a)/(4*j).totient := by
  have h4 : (4:ℕ).Coprime j := (Nat.coprime_two_left.mpr hj).pow_left 2
  have phi : (((4*j).totient:ℕ):ℝ) = 2*(j.totient:ℝ) := by
    rw [Nat.totient_mul h4,show (4:ℕ).totient=2 by decide]; push_cast; rfl
  have shift : coprimeRowModel (rows N) (clippedLiRow N) j =
      (∑ a ∈ rows N, if (a.1*a.2).Coprime j then 2*clippedLiRow N a else 0)/(4*j).totient := by
    unfold coprimeRowModel
    rw [phi]
    have double : (∑ a ∈ rows N, if (a.1*a.2).Coprime j then 2*clippedLiRow N a else 0) =
        2*∑ a ∈ rows N, if (a.1*a.2).Coprime j then clippedLiRow N a else 0 := by
      rw [mul_sum]; apply sum_congr rfl; intro _ _; split_ifs <;> ring
    rw [double]; ring
  rw [shift,← sub_div,abs_div,abs_of_nonneg (show (0:ℝ) ≤ ((4*j).totient:ℝ) by positivity)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  unfold rowPrincipalMass
  rw [← sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro a ha
  simp only [row_coprime ha]
  split_ifs
  · exact (principal_row_error N (4*j) a).le
  · simp [rowCharacterError]

/-- Multiplicity of the primitive characters contributes at most φ(d). -/
theorem small_character_mass47 {N m d : ℕ} (hd : 0<d) {E : ℝ} (hE : 0≤E)
    (H : ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → χ ≠ 1 →
      ∑ a ∈ rows N, rowCharacterError N m χ a ≤ E) : primitiveMass N m d/(d.totient:ℝ) ≤ E := by

  have card : Fintype.card (DirichletCharacter ℂ d) = d.totient := by
    letI : NeZero d := ⟨hd.ne'⟩
    simpa only [Nat.card_eq_fintype_card] using
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
  let S := (univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => χ.IsPrimitive ∧ χ ≠ 1)
  have size : (S.card:ℝ) ≤ d.totient := by
    exact_mod_cast (card_filter_le (univ : Finset (DirichletCharacter ℂ d)) _).trans_eq (by simp [card])
  apply (div_le_iff₀ (by exact_mod_cast Nat.totient_pos.mpr hd)).mpr
  have expand : primitiveMass N m d = ∑ χ ∈ S, ‖rowCharacterSum N m χ‖ := by
    unfold primitiveMass
    apply sum_congr _ (fun _ _ => rfl)
    ext χ; simp [S]
  rw [expand]
  calc
    _ ≤ ∑ _χ ∈ S, E := sum_le_sum (fun χ h => (rough_norm_le_errors χ (mem_filter.mp h).2.2).trans
      (H χ (mem_filter.mp h).2.1 (mem_filter.mp h).2.2))
    _ = E*(S.card:ℝ) := by simp [mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left size hE

end
end Erdos287PrimeTheory.Pure47

