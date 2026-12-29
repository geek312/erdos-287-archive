import Erdos287.Scheme11GroupLimits
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The relative estimates in the explicit far test imply the finite
five-group moment criterion. No asymptotic onset is used here. -/
namespace Erdos287.Scheme12Relative
open Finset Scheme5 Scheme11GroupLimits
noncomputable section

def τ : ℝ := 1/10000000
def ε : ℝ := 3/100000
def e₀ : ℝ := 1/10000
def alpha (p : ℝ) := (1-3*e₀)*p

variable {H W X p g b D B δ ℓ K : ℝ}

/-- Exact principal-term conversion for K = k + 2. Here F denotes φ(P).
This keeps the factors of X and the auxiliary mass G explicit. -/
theorem principal_conversion (k : ℕ) (M D₀ D₁ D₂ : ℝ)
    {A B P F G X : ℝ} (ha : 0 < A) (hb : 0 < B) (hp : 0 < P)
    (hf : 0 < F) (hg : 0 < G) (hx : 0 < X) :
    let L := F/P*X
    let p := A^2/(B*L)
    let H := M*B^(k+2)/P
    let B₀ := B^(k+2)
    let B₁ := B^(k+1)*A^2
    let B₂ := B^k*A^4/G
    (0 < B₀ ∧ 0 < B₁ ∧ 0 < B₂) ∧
    D₀/B₀*H = M*D₀/P ∧
    D₁/B₁*(X*p*H) = M*D₁/F ∧
    D₂/B₂*(X*p^2*H)/(G/L) = M*D₂/F := by
  dsimp only
  refine ⟨⟨by positivity,by positivity,by positivity⟩,?_,?_,?_⟩ <;>
    simp only [pow_add,pow_one] <;> field_simp

theorem mass_margin (hp : 0 < H) (hb : 0 < B)
    (lo : (1-ε)*B ≤ D) (hi : D ≤ (1+ε)*B) (err : |W-D/B*H| ≤ τ*H) :
    |W/H-1| ≤ e₀ ∧ (1-e₀)*H ≤ W ∧ W ≤ (1+e₀)*H ∧ 0 < W := by
  have a := mul_le_mul_of_nonneg_right ((le_div_iff₀ hb).mpr lo) hp.le
  have z := mul_le_mul_of_nonneg_right ((div_le_iff₀ hb).mpr hi) hp.le
  obtain ⟨l,u⟩ := abs_le.mp err
  unfold ε at a z
  unfold τ at l u
  unfold e₀
  refine ⟨abs_le.mpr ⟨?_,?_⟩,by linarith,by linarith,by linarith⟩
  · rw [le_sub_iff_add_le,le_div_iff₀ hp]; linarith
  · rw [sub_le_iff_le_add,div_le_iff₀ hp]; linarith

theorem single_margin (hh : 0 < H) (hx : 0 < X) (hx₁ : 1 ≤ X*p) (hb : 0 < B)
    (lo : (1-ε)*B ≤ D) (err : D/B*(X*p*H) ≤ (1+τ)*X*W + τ*H) :
    (1-e₀)*p*H ≤ W := by
  have xp := (zero_le_one.trans hx₁)
  have a := mul_le_mul_of_nonneg_right ((le_div_iff₀ hb).mpr lo) (mul_nonneg xp hh.le)
  have l := mul_le_mul_of_nonneg_right hx₁ hh.le
  unfold ε at a
  unfold τ at err
  unfold e₀
  apply le_of_mul_le_mul_left _ hx
  linarith only [a,l,err,hh]

theorem pair_margin (hh : 0 < H) (hx : 0 < X) (hx₂ : 1 ≤ X*p^2) (hb : 0 < B)
    (bb : 0 < b) (bc : b ≤ 1) (hg : (1-τ)*b/2 ≤ g)
    (hi : D ≤ (1+ε)*B) (err : X*W ≤ D/B*(X*p^2*H)/g + τ*H) :
    W ≤ (2/b)*(1+e₀)*p^2*H := by
  let t := X*p^2*H
  have ht : H ≤ t := by simpa [t] using mul_le_mul_of_nonneg_right hx₂ hh.le
  have ht' := hh.trans_le ht
  have gl : 0 < (1-τ)*b/2 := by unfold τ; positivity
  have a : D/B*t/g ≤ (1+ε)*t/((1-τ)*b/2) :=
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((div_le_iff₀ hb).mpr hi) ht'.le)
        (gl.le.trans hg)).trans (div_le_div_of_nonneg_left (by unfold ε; positivity) gl hg)
  have l : τ*H ≤ τ*t/b := by
    rw [le_div_iff₀ bb]
    exact (mul_le_of_le_one_right (by unfold τ; positivity) bc).trans
      (mul_le_mul_of_nonneg_left ht (by unfold τ; positivity))
  apply le_of_mul_le_mul_left _ hx
  refine err.trans ((add_le_add a l).trans ?_)
  rw [show X*(2/b*(1+e₀)*p^2*H) = 2*(1+e₀)*t/b by unfold t; ring]
  unfold τ ε e₀
  field_simp
  linarith

theorem first_strict (hδ : 1/50 ≤ δ) (hℓ : 868*Real.log 2 ≤ ℓ)
    (hk : (1-τ)*δ*(ℓ-11/10) ≤ K*p) : 12 < K*alpha p := by
  have l : 600.42 ≤ ℓ-11/10 := by linarith only [hℓ,Real.log_two_gt_d9]
  have h := mul_le_mul hδ l (by norm_num) (by linarith only [hδ])
  unfold τ at hk
  unfold alpha e₀
  linarith only [hk,h]

theorem pair_strict (hb : 447/1000 ≤ b) :
    2/b*(1+e₀)/((1-e₀)*(1-3*e₀)^2) < 112/25 := by
  have bound : 2/b ≤ 2/(447/1000) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hb
  unfold e₀
  rw [div_lt_iff₀ (by norm_num)]
  linarith only [bound]

theorem single_proportion {S : ℝ} (hp : 0 < p) (hh : 0 < H) (hu : W ≤ (1+e₀)*H)
    (hs : (1-e₀)*p*H ≤ S) : alpha p * W ≤ S := by
  unfold alpha e₀ at *
  linarith only [hs,mul_le_mul_of_nonneg_left hu hp.le,mul_pos hp hh]

theorem pair_proportion {S : ℝ} (hp : 0 < p) (hh : 0 < H) (hl : (1-e₀)*H ≤ W)
    (hb : 447/1000 ≤ b) (hs : S ≤ 2/b*(1+e₀)*p^2*H) :
    S < (112/25)*alpha p^2*W := by
  have l := mul_le_mul_of_nonneg_left hl (sq_nonneg p)
  have m := mul_lt_mul_of_pos_right ((div_lt_iff₀ (by unfold e₀; norm_num)).mp (pair_strict hb)) (show 0 < p^2*H by positivity)
  unfold alpha e₀ at *
  linarith only [l,m,hs]


/- The summation lemmas in Scheme11GroupLimits are private. We use
   the same finite double count with explicit bounds at this scale. -/
section Count
variable {G m : ℕ}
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


end Count

variable {m : ℕ} {A : Fin 5 × Fin m → ℕ} {S : Finset ℕ} {w : ℕ → ℝ}

/-- The local means are measured against their positive reference
values. The error hypotheses use the exact reference ratios Xp
and Xp²/g, where g is G/L. Only the required sides of the single
and pair estimates enter the conclusion. -/
structure Estimates (A : Fin 5 × Fin m → ℕ) (S : Finset ℕ) (w : ℕ → ℝ)
    (H X p g b δ ℓ : ℝ) (B₀ B₁ B₂ D₀ : ℝ)
    (D₁ : Fin 5 → Fin m → ℝ) (D₂ : Fin 5 → Fin m → Fin m → ℝ) : Prop where
  scale : 0 < H
  log_pos : 0 < X
  first_size : 1 ≤ X*p
  pair_size : 1 ≤ X*p^2
  b_lower : 447/1000 ≤ b
  b_upper : b ≤ 1
  delta_lower : 1/50 ≤ δ
  ell_lower : 868*Real.log 2 ≤ ℓ
  normalizer : (1-τ)*b/2 ≤ g
  mean_lower : (1-τ)*δ*(ℓ-11/10) ≤ (5:ℝ)*m*p
  ref_pos : 0 < B₀ ∧ 0 < B₁ ∧ 0 < B₂
  mass_model : (1-ε)*B₀ ≤ D₀ ∧ D₀ ≤ (1+ε)*B₀
  single_model : ∀ a i, (1-ε)*B₁ ≤ D₁ a i
  pair_model : ∀ a i j, i ≠ j → D₂ a i j ≤ (1+ε)*B₂
  mass_error : |(∑ n ∈ S,w n) - D₀/B₀*H| ≤ τ*H
  single_error : ∀ a i, D₁ a i/B₁*(X*p*H) ≤
    (1+τ)*X * (∑ n ∈ S, w n * (hit A n a i : ℝ)) + τ*H
  pair_error : ∀ a i j, i ≠ j →
    X * (∑ n ∈ S, w n * (hit A n a i : ℝ) * (hit A n a j : ℝ)) ≤
    D₂ a i j/B₂*(X*p^2*H)/g + τ*H

theorem controlled_five {B₀ B₁ B₂ D₀ : ℝ}
    {D₁ : Fin 5 → Fin m → ℝ} {D₂ : Fin 5 → Fin m → Fin m → ℝ}
    (h : Estimates A S w H X p g b δ ℓ B₀ B₁ B₂ D₀ D₁ D₂) :
    ControlledMoments 12 (9/2) S w (count A) := by
  have hp : 0 < p := pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one h.first_size) h.log_pos.le
  have hb : 0 < b := lt_of_lt_of_le (by norm_num) h.b_lower
  obtain ⟨b₀,b₁,b₂⟩ := h.ref_pos
  obtain ⟨_,lo,hi,wi⟩ := mass_margin h.scale b₀ h.mass_model.1 h.mass_model.2 h.mass_error
  refine controlled_of_localized (α:=alpha p) (by norm_num) (by norm_num) ⟨wi,?_,?_,?_⟩
  · rw [Nat.cast_ofNat]
    exact (first_strict h.delta_lower h.ell_lower h.mean_lower).le
  · exact fun a i => single_proportion hp h.scale hi
      (single_margin h.scale h.log_pos h.first_size b₁ (h.single_model a i) (h.single_error a i))
  · intro a i j ne
    have up := pair_margin h.scale h.log_pos h.pair_size b₂ hb h.b_upper h.normalizer
      (h.pair_model a i j ne) (h.pair_error a i j ne)
    exact (pair_proportion hp h.scale lo h.b_lower up).le.trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) wi.le)

end
end Erdos287.Scheme12Relative
