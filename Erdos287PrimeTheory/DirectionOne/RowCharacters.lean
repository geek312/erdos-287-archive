import Erdos287PrimeTheory.DirectionOne.Characters
import Erdos287PrimeTheory.DirectionOne.RowBounds
import Erdos287PrimeTheory.CaiLuTransfer

/-! Passing prime interval bounds through the cofactor masks on the switched rows. -/
open Finset Filter Real OAI.LargePrimeGaps
open scoped Classical Topology
namespace Erdos287PrimeTheory.Chen
noncomputable section

theorem rowPrimes_eq_real {N : ℕ} {a : ℕ × ℕ} (h : a ∈ switchRows N) :
    rowPrimes N a = (Ico ⌈rowLo N a⌉₊ ⌈rowHi N a⌉₊).filter Nat.Prime := by
  rcases a with ⟨r,s⟩
  obtain ⟨_,_,hr,_,hs,_⟩ := mem_switchRows.mp h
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

/-- Independent of the character, restricting the third prime to the
units modulo the extra cofactor costs at most its number of prime divisors. -/
theorem masked_prime_sum_cost (m : ℕ) (hm : 0 < m) (S : Finset ℕ) (hp : ∀ t ∈ S, t.Prime)
    {d : ℕ} (χ : DirichletCharacter ℂ d) :
    ‖(∑ t ∈ S, if t.Coprime m then χ (t : ZMod d) else 0) -
      (∑ t ∈ S, χ (t : ZMod d))‖ ≤ 2*Real.log m := by
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ t ∈ S, ‖(if t.Coprime m then χ (t:ZMod d) else 0)-χ (t:ZMod d)‖ := norm_sum_le .. 
    _ ≤ ∑ t ∈ S, if ¬t.Coprime m then (1:ℝ) else 0 := by
      apply sum_le_sum
      intro t _
      by_cases hc : t.Coprime m
      · rw [if_pos hc]; simp [hc]
      · simpa [hc] using χ.norm_le_one (t:ZMod d)
    _ = _ := by rw [← sum_filter]; simp
    _ ≤ _ := prime_mask_card hm S hp

/-- An interval estimate has been stated before averaging over rows. -/
def PrimeIntervalBound (K A : ℕ) : Prop :=
  ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℝ in atTop, ∀ (d : ℕ) (χ : DirichletCharacter ℂ d) (l u : ℝ),
    0<d → χ.IsPrimitive → (d:ℝ)≤(Real.log X)^K → X^(1/3:ℝ)≤l → l≤u → u≤X →
    ‖(∑ v ∈ (Ico ⌈l⌉₊ ⌈u⌉₊).filter Nat.Prime, χ (v:ZMod d)) -
      (if χ=1 then ((∫ t in l..u, 1/Real.log t : ℝ):ℂ) else 0)‖ ≤ C*u/(Real.log X)^A

def rowCharacterError (N m : ℕ) {d : ℕ} (χ : DirichletCharacter ℂ d) (a : ℕ × ℕ) : ℝ :=
  ‖(∑ v ∈ rowPrimes N a, if v.Coprime m then χ (v : ZMod d) else 0) -
    (if χ=1 then ((2*clippedLiRow N a : ℝ):ℂ) else 0)‖

theorem row_errors_mean {K A : ℕ} (h : PrimeIntervalBound K (A+1)) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop, ∀ (m d : ℕ) (χ : DirichletCharacter ℂ d),
      0 < m → (m:ℝ)≤windowX N → 0<d → χ.IsPrimitive → (d:ℝ)≤(Real.log (windowX N))^K →
      ∑ a ∈ switchRows N, rowCharacterError N m χ a ≤ C*windowX N/(Real.log (windowX N))^A := by
  obtain ⟨C,hC,hrow⟩ := h
  have xinf : Tendsto windowX atTop atTop :=
    (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop (by norm_num)
  refine ⟨2*(1+C),by positivity,?_⟩
  filter_upwards [xinf.eventually hrow,xinf.eventually (eventually_mask_cost (A+1)),
    (Real.tendsto_log_atTop.comp xinf).eventually_ge_atTop 1] with N H cost loglarge
  intro m d χ hm hmX hd hp hdX
  let X := windowX N
  let L := Real.log X
  change 1 ≤ L at loglarge
  have lp : 0 < L := by linarith
  have step (a : ℕ × ℕ) (ha : a ∈ switchRows N) :
      rowCharacterError N m χ a ≤ (1+C)*rowHi N a/L^(A+1) := by
    obtain ⟨hl,he,hu⟩ := row_endpoint_sizes ha
    have unmask := H d χ _ _ hd hp hdX hl he hu
    rw [← rowPrimes_eq_real ha] at unmask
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
  have s := sum_rowHi N
  have Hlog : (harmonic (2*N):ℝ) ≤ 2*L := by
    have z : 1 ≤ log ((2*N : ℕ):ℝ) := by simpa [L,X,windowX] using loglarge
    simpa [L,X,windowX] using (harmonic_le_twice_log le_rfl z)
  calc
    _ = ((1+C)*(∑ a ∈ switchRows N, rowHi N a))/L^(A+1) := by rw [← sum_div,← Finset.mul_sum]
    _ ≤ (1+C)*(X*(2*L))/L^(A+1) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact s.trans (mul_le_mul_of_nonneg_left Hlog (by positivity))
    _ = _ := by change _ = 2*(1+C)*X/L^A; rw [pow_succ]; field_simp <;> ring

end
end Erdos287PrimeTheory.Chen