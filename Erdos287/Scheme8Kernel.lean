import Erdos287.Scheme8

/-!
# Transferring the product test and the pair sieve to the finite criterion

I₀,J₀,C₀ are the three integrals before restricting to the simplex.
C denotes the integral with two coordinates integrated out (L₂ in the
paper). The analytic evaluations, including the tail bound on J, are
explicit inputs. No constant loss is absorbed in the pair estimate.
-/
namespace Erdos287.Scheme8
open Scheme7 Finset Filter Topology

noncomputable def retention : ℝ := 1 - (46/125 : ℝ)^20
noncomputable def sieveConstant : ℝ := 2/(54549/100000 : ℝ)

structure KernelBounds (m : ℕ) (I J C : ℝ) where
  L : ℝ
  I₀ : ℝ
  J₀ : ℝ
  C₀ : ℝ
  width : 76200000000 ≤ L
  mass : 0 < I
  first : 0 < J₀
  second : 0 ≤ C
  box : I₀ * C₀ = J₀^2
  scale : L^2/(1000000*(L+11/10)) * I₀ ≤ 11*(m:ℝ)*J₀
  mass_le : I ≤ I₀
  first_ge : retention * J₀ ≤ J
  pair_le : C ≤ C₀

variable {m : ℕ} {I J C : ℝ}

theorem kernel_ratios (k : KernelBounds m I J C) :
    0 < J / I ∧ 76000 < 11*(m : ℝ)*(J/I) ∧
    sieveConstant * C/I < 366644/100000 * (J/I)^2 := by
  have hr : 0 < retention := by norm_num [retention]
  have hc : 0 < sieveConstant := by norm_num [sieveConstant]
  have hi := k.mass
  have hj := (mul_pos hr k.first).trans_le k.first_ge
  have hi₀ := hi.trans_le k.mass_le
  obtain ⟨large,small,_⟩ := kernel_margins k.width
  change 76000 < retention*k.L^2/(1000000*(k.L+11/10)) at large
  change sieveConstant / retention^2 < (366644:ℝ)/100000 at small
  rw [mul_div_assoc] at large
  rw [div_lt_iff₀ (pow_pos hr 2)] at small
  refine ⟨div_pos hj hi, ?_, ?_⟩
  · rw [← mul_div_assoc,lt_div_iff₀ hi]
    calc
      _ ≤ 76000*k.I₀ := mul_le_mul_of_nonneg_left k.mass_le (by norm_num)
      _ < retention * (k.L^2/(1000000*(k.L+11/10))) * k.I₀ :=
        mul_lt_mul_of_pos_right large hi₀
      _ ≤ retention * (11*(m:ℝ)*k.J₀) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left k.scale hr.le
      _ = 11*(m:ℝ)*(retention * k.J₀) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left k.first_ge (by positivity)
  · have hprod : I * C ≤ k.J₀^2 := by
      rw [← k.box]
      exact mul_le_mul k.mass_le k.pair_le k.second hi₀.le
    have h : sieveConstant * (I*C) < 366644/100000 * J^2 := by
      calc
        _ ≤ sieveConstant * k.J₀^2 := mul_le_mul_of_nonneg_left hprod hc.le
        _ < 366644/100000 * retention^2 * k.J₀^2 :=
          mul_lt_mul_of_pos_right small (pow_pos k.first 2)
        _ = 366644/100000 * (retention * k.J₀)^2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (mul_pos hr k.first).le k.first_ge _) (by norm_num)
    rw [div_pow,← mul_div_assoc,lt_div_iff₀ (pow_pos hi 2)]
    rw [show sieveConstant*C/I * (I : ℝ)^2 = sieveConstant * (I*C) by field_simp]
    exact h

/-- The analytic inputs are normalized by the model mass H = H₀ I.
For a pair, an upper limit suffices. -/
def SieveAsymptotics (F : ElevenArray m) (w : ℕ → ℕ → ℝ) (H : ℕ → ℝ)
    (I J C : ℝ) : Prop :=
  (∀ᶠ N in atTop, 0 < H N ∧ ∀ n ∈ elevenWindow N, 0 ≤ w N n) ∧
  Tendsto (fun N => (∑ n ∈ elevenWindow N, w N n) / H N) atTop (𝓝 1) ∧
  (∀ g i, Tendsto (fun N =>
    (∑ n ∈ elevenWindow N, w N n * (hit F n g i : ℝ)) / H N) atTop (𝓝 (J/I))) ∧
  (∀ g i j, i ≠ j → ∀ d : ℝ, sieveConstant * C/I < d → ∀ᶠ N in atTop,
    (∑ n ∈ elevenWindow N, w N n * (hit F n g i : ℝ) * (hit F n g j : ℝ)) / H N ≤ d)

theorem limits_of_sieve_asymptotics {F : ElevenArray m} {w : ℕ → ℕ → ℝ} {H : ℕ → ℝ}
    (k : KernelBounds m I J C) (h : SieveAsymptotics F w H I J C) :
    SiteLimits F w H (J/I) := by
  obtain ⟨pos,large,small⟩ := kernel_ratios k
  exact ⟨pos,large.le,h.1,h.2.1,h.2.2.1,fun g i j ne => h.2.2.2 g i j ne _ small⟩

/-- Finiteness from the product integral bounds and the asymptotics of
the sieve on a fixed array. This statement requires no effective onset. -/
theorem finite_of_sieve_asymptotics {F : ElevenArray m} {w : ℕ → ℕ → ℝ} {H : ℕ → ℝ}
    (k : KernelBounds m I J C) (h : SieveAsymptotics F w H I J C) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  obtain ⟨_,supply⟩ := supply_of_limits (limits_of_sieve_asymptotics k h)
  exact finite_of_sieve_supply F supply

end Erdos287.Scheme8
