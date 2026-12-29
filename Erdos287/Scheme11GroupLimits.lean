import Erdos287.Scheme11TwentySix
import Erdos287.Scheme11Product
import Erdos287.Scheme9GRHIsolatedScales

/-! From normalized single-site and ordered-pair estimates to a uniform
group moment criterion. The numerical slack comes solely from Strict. -/
namespace Erdos287.Scheme11GroupLimits

open Filter Topology Finset Scheme5 Scheme9Isolation Scheme11Product
noncomputable section

variable {G m d L : ℕ} {A : Fin G × Fin m → ℕ}
  {T : ℕ → Finset ℕ} {w : ℕ → ℕ → ℝ} {H : ℕ → ℝ} {b μ β I J C : ℝ}

def hit (A : Fin G × Fin m → ℕ) (n : ℕ) (g : Fin G) (i : Fin m) : ℕ :=
  if Nat.Prime (A (g,i)*n+1) then 1 else 0

def count (A : Fin G × Fin m → ℕ) (n : ℕ) (g : Fin G) :=
  (univ.filter fun i : Fin m => Nat.Prime (A (g,i)*n+1)).card

private theorem hits_eq (A : Fin G × Fin m → ℕ) (n : ℕ) (g : Fin G) :
    count A n g = ∑ i, hit A n g i := by
  simp [count,hit]

private theorem pair_hits_eq (A : Fin G × Fin m → ℕ) (n : ℕ) (g : Fin G) :
    count A n g * (count A n g - 1) =
    ∑ i, ∑ j, if i = j then 0 else hit A n g i * hit A n g j := by
  apply Nat.add_right_cancel (m := count A n g)
  rw [show count A n g * (count A n g - 1) + count A n g =
      count A n g * count A n g by
    cases count A n g with
    | zero => decide
    | succ t => simp only [Nat.succ_sub_one]; ring]
  rw [hits_eq, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Finset.mul_sum]
  have diag : hit A n g i = ∑ j : Fin m, if i = j then hit A n g i else 0 := by simp
  conv_rhs => rhs; rw [diag]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro j _
  by_cases h : i = j
  · subst j
    simp [hit]
  · simp [h]

/-- With W the mass, every individual marked prime has weight at least
α W. Every ordered pair of distinct marks in a group has weight at most
β α² W. The normalized first moment is required to reach μ. -/
private def LocalizedMoments (A : Fin G × Fin m → ℕ) (T : Finset ℕ)
    (w : ℕ → ℝ) (μ β α : ℝ) : Prop :=
  let W := ∑ n ∈ T, w n
  0 < W ∧ μ ≤ (G:ℝ) * m * α ∧
  (∀ g i, α * W ≤ ∑ n ∈ T, w n * (hit A n g i : ℝ)) ∧
  (∀ g i j, i ≠ j →
      (∑ n ∈ T, w n * (hit A n g i : ℝ) * (hit A n g j : ℝ)) ≤ β * α^2 * W)

/-- Summing the off-diagonal estimate loses at most the factor m²
in each group. We do not need to exploit the extra saving (m-1)/m. -/
private theorem controlled_of_localized {A : Fin G × Fin m → ℕ}
    {T : Finset ℕ} {w : ℕ → ℝ} {μ β α : ℝ} (hμ : 0 < μ) (hβ : 0 ≤ β)
    (h : LocalizedMoments A T w μ β α) :
    ControlledMoments μ β T w (count A) := by
  let W := ∑ n ∈ T, w n
  let J := ∑ n ∈ T, w n * ((∑ g, count A n g : ℕ) : ℝ)
  let L := ∑ n ∈ T, w n *
    ((∑ g, count A n g * (count A n g - 1) : ℕ) : ℝ)
  obtain ⟨hw,hmean,hfirst,hpair⟩ := h
  change 0 < W at hw
  have first : (G:ℝ) * (m : ℝ) * α * W ≤ J := by
    calc
      _ = ∑ _g : Fin G, ∑ _i : Fin m, α * W := by simp; ring
      _ ≤ ∑ g, ∑ i, ∑ n ∈ T, w n * (hit A n g i : ℝ) :=
        sum_le_sum (fun g _ => sum_le_sum (fun i _ => hfirst g i))
      _ = J := by
        unfold J
        simp_rw [hits_eq, Nat.cast_sum, Finset.mul_sum]
        rw [Finset.sum_comm (s := T)]
        exact sum_congr rfl (fun _ _ => Finset.sum_comm)
  have pairs : L ≤ (G:ℝ) * (m : ℝ)^2 * (β * α^2 * W) := by
    calc
      L = ∑ g, ∑ i, ∑ j, ∑ n ∈ T,
          w n * ((if i = j then 0 else hit A n g i * hit A n g j : ℕ) : ℝ) := by
        unfold L
        simp_rw [pair_hits_eq, Nat.cast_sum, Finset.mul_sum]
        rw [Finset.sum_comm (s := T)]
        refine sum_congr rfl ?_
        intro g _
        rw [Finset.sum_comm (s := T)]
        exact sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ ≤ ∑ _g : Fin G, ∑ _i : Fin m, ∑ _j : Fin m, β * α^2 * W := by
        refine sum_le_sum fun g _ => sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
        by_cases hij : i = j
        · simp only [hij, if_true, Nat.cast_zero, mul_zero, sum_const_zero]
          positivity
        · simpa only [if_neg hij, Nat.cast_mul, ← mul_assoc] using hpair g i j hij
      _ = _ := by simp; ring
  change 0 < W ∧ μ * W ≤ J ∧ (G : ℕ) * W * L ≤ β * J ^ 2
  have low := mul_le_mul_of_nonneg_right hmean hw.le
  refine ⟨hw, low.trans first, ?_⟩
  calc
    _ ≤ (G:ℝ) * W * ((G:ℝ) * (m : ℝ)^2 * (β * α^2 * W)) :=
      mul_le_mul_of_nonneg_left pairs (by positivity)
    _ = β * ((G:ℝ) * (m : ℝ) * α * W)^2 := by ring
    _ ≤ β * J ^ 2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ((mul_pos hμ hw).le.trans low) first _) hβ


/-- The pair assertion is a limsup bound, with no convergence rate or
uniformity in a varying number of sites. -/
def SiteLimits (A : Fin G × Fin m → ℕ) (T : ℕ → Finset ℕ)
    (w : ℕ → ℕ → ℝ) (H : ℕ → ℝ) (b I J C : ℝ) : Prop :=
  (∀ᶠ N in atTop, 0 < H N ∧ ∀ n ∈ T N, 0 ≤ w N n) ∧
  Tendsto (fun N => (∑ n ∈ T N, w N n) / H N) atTop (𝓝 1) ∧
  (∀ g i, Tendsto (fun N =>
    (∑ n ∈ T N, w N n * (hit A n g i : ℝ)) / H N) atTop (𝓝 (J/I))) ∧
  (∀ g i j, i ≠ j → ∀ a : ℝ, (2/b)*C/I < a → ∀ᶠ N in atTop,
    (∑ n ∈ T N, w N n * (hit A n g i : ℝ) * (hit A n g j : ℝ)) / H N ≤ a)

private theorem slack (p : Strict (G*m) b μ β I J C) :
    ∃ α < J/I, μ ≤ (G:ℝ)*m*α ∧ (2/b)*C/I < β*α^2 := by
  obtain ⟨hi,_,hlo,hhi⟩ := p
  have low : μ < (G:ℝ)*m*(J/I) := by
    push_cast at hlo
    rw [← mul_div_assoc,lt_div_iff₀ hi]
    exact hlo
  have high : (2/b)*C/I < β*(J/I)^2 := by
    rw [div_pow, ← mul_div_assoc, lt_div_iff₀ (pow_pos hi 2)]
    rw [show (2/b)*C/I * (I:ℝ)^2 = (2/b)*(I*C) by field_simp]
    exact hhi
  have t : Tendsto (fun x : ℝ => x) (𝓝[<] (J/I)) (𝓝 (J/I)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hh : ∀ᶠ α in 𝓝[<] (J/I), α < J/I := self_mem_nhdsWithin
  obtain ⟨α,hα,ha,hb⟩ := (hh.and
    (((t.const_mul ((G:ℝ)*m)).eventually_const_lt low).and
    (((t.pow 2).const_mul β).eventually_const_lt high))).exists
  exact ⟨α,hα,ha.le,hb⟩

theorem controlled_of_limits (hμ : 0 < μ) (hβ : 0 ≤ β)
    (p : Strict (G*m) b μ β I J C) (s : SiteLimits A T w H b I J C) :
    ∀ᶠ N in atTop, (∀ n ∈ T N, 0 ≤ w N n) ∧
      ControlledMoments μ β (T N) (w N) (count A) := by
  obtain ⟨α,hα,hlo,hhi⟩ := slack p
  obtain ⟨a,ha,ha'⟩ := exists_between hhi
  obtain ⟨pos,mass,single,pair⟩ := s
  have single' : ∀ᶠ N in atTop, ∀ g i,
      α * ((∑ n ∈ T N, w N n) / H N) <
        (∑ n ∈ T N, w N n * (hit A n g i : ℝ)) / H N :=
    eventually_all.mpr fun g => eventually_all.mpr fun i =>
      (mass.const_mul α).eventually_lt (single g i) (by simpa using hα)
  have pair' : ∀ᶠ N in atTop, ∀ g i j, i ≠ j →
      (∑ n ∈ T N, w N n * (hit A n g i : ℝ) * (hit A n g j : ℝ)) / H N ≤ a := by
    refine eventually_all.mpr fun g => eventually_all.mpr fun i =>
      eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    exact (pair g i j hij a ha).mono fun _ hn _ => hn
  have up := (mass.const_mul (β*α^2)).eventually_const_lt
    (show a < β*α^2*1 by simpa using ha')
  filter_upwards [pos, mass.eventually_const_lt zero_lt_one,
    single',pair',up] with N hn hw hs hp hu
  refine ⟨hn.2,controlled_of_localized hμ hβ (α := α) ?_⟩
  refine ⟨by simpa using (lt_div_iff₀ hn.1).mp hw,hlo,?_,?_⟩
  · intro g i
    have hl := hs g i
    rw [← mul_div_assoc] at hl
    exact ((div_lt_div_iff_of_pos_right hn.1).mp hl).le
  · intro g i j ne
    have hl := (hp g i j ne).trans hu.le
    rw [← mul_div_assoc] at hl
    exact (div_le_div_iff_of_pos_right hn.1).mp hl

theorem grouped_supply (F : GroupedConstellation G d m) (hμ : 0 < μ) (hβ : 0 ≤ β)
    (p : Strict (G*m) b μ β I J C)
    (s : SiteLimits (fun z : Fin G × Fin m => F.slope z.1 z.2) sampleWindow w H b I J C) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ v : ℕ → ℝ, (∀ n ∈ sampleWindow N, 0 ≤ v n) ∧
      ControlledMoments μ β (sampleWindow N) v (primeCounts F) := by
  apply eventually_atTop.mp
  filter_upwards [controlled_of_limits hμ hβ p s] with N hn
  exact ⟨w N,hn⟩

theorem grid_supply (F : Grid L m) (φ : Fin G → Fin L) (hμ : 0 < μ) (hβ : 0 ≤ β)
    (p : Strict (G*m) b μ β I J C)
    (s : SiteLimits (fun z : Fin G × Fin m => F.slope (φ z.1) z.2) sampleWindow w H b I J C) :
    ∃ N₀ : ℕ, MomentSupply F φ N₀ μ β := by
  unfold MomentSupply
  apply eventually_atTop.mp
  filter_upwards [controlled_of_limits hμ hβ p s] with N hn
  exact ⟨w N,hn⟩


/-- The 981 bins can have different weights and normalizations. -/
theorem far_supply (F : Grid 1032 m) (p : Strict (5*m) b 12 (9/2) I J C)
    (s : ∀ j : Fin 1001, 20 ≤ j.val → ∃ w H,
      SiteLimits (fun z : Fin 5 × Fin m => F.slope (far j z.1) z.2)
        sampleWindow w H b I J C) :
    ∃ N₀, FarSupply F N₀ := by
  have e : ∀ᶠ N in atTop, ∀ j : Fin 1001, 20 ≤ j.val →
      ∃ v : ℕ → ℝ, (∀ n ∈ sampleWindow N, 0 ≤ v n) ∧
      ControlledMoments 12 (9/2) (sampleWindow N) v (Counts F (far j)) := by
    apply eventually_all.mpr
    intro j
    by_cases hj : 20 ≤ j.val
    · obtain ⟨w,H,hs⟩ := s j hj
      filter_upwards [controlled_of_limits (by norm_num : (0:ℝ) < 12)
        (by norm_num : (0:ℝ) ≤ 9/2) p hs] with N hn
      exact fun _ => ⟨w N,hn⟩
    · exact Eventually.of_forall fun _ h => (hj h).elim
  obtain ⟨N₀,hN⟩ := eventually_atTop.mp e
  exact ⟨N₀,fun j hj N h => hN N h j hj⟩

theorem finite_26 (hμ : 0 < μ) (hβ : 0 ≤ β)
    (margin : 7*26+7*β*μ < 26*μ)
    (p : Strict (26*m) b μ β I J C)
    (s : SiteLimits (Scheme11TwentySix.slopes m) sampleWindow w H b I J C) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite := by
  obtain ⟨_,hs⟩ := grouped_supply (Scheme11TwentySix.array m) hμ hβ p s
  exact Scheme11TwentySix.finite_of_moments hμ margin hs

end
end Erdos287.Scheme11GroupLimits
