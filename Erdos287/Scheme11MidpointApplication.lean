import Erdos287.Scheme11MidpointLP
import Erdos287.Scheme11GroupLimits

/-! Midpoint certificates evaluated on the actual smooth tests. A site
estimate at a single sufficiently late smoothing index suffices. -/
namespace Erdos287.Scheme11MidpointApplication
open Filter Scheme5 Scheme7 Scheme11Product Scheme11Midpoint
open Scheme11Applications Scheme11GroupLimits
noncomputable section

variable {m r : ℕ} {b δ μ β I J C : ℝ}

def SmoothLimits {G : ℕ} (A : Fin G × Fin m → ℕ) (T : ℕ → Finset ℕ)
    (b δ : ℝ) (n : ℕ) : Prop :=
  let V := smoothValue (G*m) δ
  ∃ w H, SiteLimits A T w H b (V 0 n) (V 1 n) (V 2 n)

private theorem exclude_eleven (F : ElevenArray m) {N₀ : ℕ}
    (supply : ∀ N ≥ N₀, ∃ w : ℕ → ℝ, (∀ n ∈ elevenWindow N, 0 ≤ w n) ∧
      MomentSurplus 3 (elevenWindow N) w F.counts)
    {M : ℕ} (large : M11 F N₀ ≤ M) : ¬ ExceptionalMax M := by
  let N := 100 * M / (101 * F.U)
  have up := F.scale_pos
  have pos : 0 < 101 * F.U := by omega
  have low : max N₀ (max (BThreshold (3 * F.U) + 1) 253) ≤ N := by
    apply (Nat.le_div_iff_mul_le pos).mpr
    rw [Nat.mul_comm]
    unfold M11 at large
    omega
  obtain ⟨w,hw,hc⟩ := supply N (by omega)
  apply F.not_exceptionalMax_of_moments (by omega) hw hc
  · rw [← Nat.mul_assoc]
    exact Nat.mul_div_le _ _
  · have rem : 100 * M < (N + 1) * (101 * F.U) :=
      (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self N)
    have size : 253 * F.U ≤ F.U * N := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left F.U (by omega)
    rw [Nat.mul_comm (N+1), Nat.mul_assoc 101, Nat.mul_add F.U, Nat.mul_one] at rem
    omega

theorem finite_eleven (F : ElevenArray m) (hm : 0 < μ) (hb : 0 ≤ β)
    (margin : 3*11+3*β*μ < 11*μ)
    (p : Strict (11*m) b μ β I J C)
    {w : ℕ → ℕ → ℝ} {H : ℕ → ℝ}
    (s : SiteLimits (fun z : Fin 11 × Fin m => F.slope z.1 z.2) elevenWindow w H b I J C) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  have e : ∀ᶠ N in atTop, ∃ v : ℕ → ℝ, (∀ n ∈ elevenWindow N, 0 ≤ v n) ∧
      MomentSurplus 3 (elevenWindow N) v F.counts := by
    filter_upwards [controlled_of_limits hm hb p s] with N hn
    exact ⟨w N, hn.1, moment_surplus_of_controlled (by decide) hm
      (by push_cast; exact margin) hn.2⟩
  obtain ⟨N₀,supply⟩ := eventually_atTop.mp e
  have bound {M : ℕ} (hex : ExceptionalMax M) : M < M11 F N₀ :=
    lt_of_not_ge (fun h => exclude_eleven F supply h hex)
  constructor
  · exact (Set.finite_Iio (M11 F N₀)).subset (fun _ h => bound h)
  · apply (Set.finite_Iio (M11 F N₀)).subset
    rintro _ ⟨A,hA,rfl⟩
    have incl : A ⊆ Finset.Icc 1 (A.max' hA.nonempty) := by
      intro a ha
      exact Finset.mem_Icc.mpr ⟨le_trans (by decide : 1 ≤ 2) (hA.two_le a ha), A.le_max' a ha⟩
    have hcard : A.card ≤ A.max' hA.nonempty := by simpa using Finset.card_le_card incl
    exact lt_of_le_of_lt hcard (bound ⟨A,hA,rfl⟩)

private theorem apply_eleven (hm : m = 2^r) (hp : 0 < μ) (hb : 0 ≤ β)
    (p : Certificate 11 3 r b δ μ β) :
    ∀ᶠ n in atTop, ∀ F : ElevenArray m,
      SmoothLimits (fun z : Fin 11 × Fin m => F.slope z.1 z.2) elevenWindow b δ n →
      {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  have smooth : SmoothPass (11*m) b δ μ β := by rw [hm]; exact p.smooth
  filter_upwards [smooth] with n hn
  rintro F ⟨w,H,s⟩
  exact finite_eleven F hp hb (by simpa using p.margin) hn.2.2.2.2.2 s

private theorem apply_twenty_six (hm : m = 2^r) (hp : 0 < μ) (hb : 0 ≤ β)
    (p : Certificate 26 7 r b δ μ β) :
    ∀ᶠ n in atTop, SmoothLimits (Scheme11TwentySix.slopes m) sampleWindow b δ n →
      {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  have smooth : SmoothPass (26*m) b δ μ β := by rw [hm]; exact p.smooth
  filter_upwards [smooth] with n hn
  rintro ⟨w,H,s⟩
  exact finite_26 hp hb (by simpa using p.margin) hn.2.2.2.2.2 s

theorem eleven_midpoint_finiteness (hm : m = 2^100388495) :
    ∀ᶠ n in atTop, ∀ F : ElevenArray m,
      SmoothLimits (fun z : Fin 11 × Fin m => F.slope z.1 z.2) elevenWindow
        (109157980279197/200000000000000) (15156120281083/216000000000000000) n →
      {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite :=
  apply_eleven hm (by norm_num) (by norm_num) eleven_group_midpoint_certificate

theorem twenty_six_midpoint_finiteness (hm : m = 2^1783596) :
    ∀ᶠ n in atTop, SmoothLimits (Scheme11TwentySix.slopes m) sampleWindow
        (135569990521589/250000000000000) (1042130274595957/1296000000000000000) n →
      {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite :=
  apply_twenty_six hm (by norm_num) (by norm_num) twenty_six_group_midpoint_certificate

end
end Erdos287.Scheme11MidpointApplication

