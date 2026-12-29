import verification.weighted.Scheme13BudgetBound

/-! The dimension bound for the full weighted common-test criterion.
A row can be padded by sites with score zero. Active sites are used
at most once. No symmetry or nonnegativity of the function or of the
site scores is assumed. -/
namespace Erdos287.Scheme13FreeDimension
open Real Finset Erdos287GapTheory.Maynard.Cube
open Scheme13WindowDual Scheme13BoxInner Scheme13RowGram Scheme13SimplexUpper
open Scheme13GroupGram Scheme13SignedPrice
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000

def Weighted (K : ℕ) (θ D : ℝ) :=
  ∃ (g m : ℕ) (z : Fin g → Fin m → Fin K) (c : Fin g → Fin m → ℝ)
    (x w : Fin g → ℝ) (M b δ : ℝ) (f : V K → ℝ),
    2 ≤ K ∧ Active z c ∧ 0 < M ∧ (∀ i, 0 < w i) ∧
    (∀ S, Independent (exp 1) x S → ∑ i ∈ S, w i ≤ M) ∧
    0 < δ ∧ 2*δ ≤ b ∧ b ≤ θ ∧ D*δ ≤ 1 ∧ Continuous f ∧ Vanish δ f ∧
    0 < dot δ f f ∧ M*dot δ f f*(∑ i, price δ f (z i) (c i) b / w i) <
      (∑ i, single δ f (z i) (c i))^2

variable {K : ℕ} {θ D : ℝ}

theorem reduce (test : Weighted K θ D) (hd : 4 ≤ D) :
    ∃ G d : ℕ, 0 < G ∧ 0 < d ∧ 10000*G ≤ 37183*d ∧ 2*(d:ℝ) < θ*G ∧
       (d:ℝ)*G*(θ*D-2) < (θ*G-2*d)*(log K+1) := by
  obtain ⟨g,m,z,c,x,w,M,b,δ,f,hk,hz,hm,hw,cover,hδ,hb,ht,hD,hf,v,hi,ok⟩ := test
  have q := Scheme13CommonTest.obstruction z c hf hi hδ hb (exp_pos 1).le hw cover ok
  have hu : 2*δ < b := by
    apply lt_of_le_of_lt _ q
    rw [le_div_iff₀ (by positivity)]
    linarith only [hD,mul_le_mul_of_nonneg_right hd hδ.le,
      mul_le_mul_of_nonneg_right exp_one_lt_d9.le hδ.le,hδ]
  let I := dot δ f f
  let a := (b-2*δ)*I
  let t := fun i => row δ f (z i) (c i)
  have bp : 0 < b := by linarith
  have ap : 0 < a := mul_pos (sub_pos.mpr hu) hi
  have nn : ∀ i, 0 ≤ t i := fun _ => row_nn hδ hf _ _
  have pn : ∀ i, 0 ≤ price δ f (z i) (c i) b := by
    intro i
    apply nonneg_of_mul_nonneg_right _ hi
    exact le_trans (mul_nonneg (by positivity) (sq_nonneg _)) (price_lower _ _ hδ hb hf hi)
  have rv : ∀ i, 0 ≤ value a b (t i) := by
    intro i
    unfold value
    have := nn i
    positivity
  obtain ⟨S,d,dp,ne,geo,p⟩ :=
    Scheme13PanelWeights.select (exp_pos 1).le hi hm hw cover pn rv
      (fun i => cost hδ hu hf hi (z i) (c i)) ok
  have cap : ∑ i ∈ S, t i ≤ hits δ f :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => nn i)).trans
      (total hδ hf hz)
  have l := Scheme13BudgetBound.combine ne ap bp nn cap p
  have gp := card_pos.mpr ne
  exact ⟨S.card,d,gp,dp,Scheme13BudgetBound.global gp dp geo hd hδ hD hi
    (hits_nn hδ hf) hu ht (log_form hk hδ v hf) l⟩

theorem bound {U : ℝ} (h : Weighted K θ D) (hd : 4 ≤ D)
    (low : ∀ {G d : ℕ}, 10000*G ≤ 37183*d → 2*(d:ℝ) < θ*G →
      (θ*G-2*(d:ℝ))*U ≤ (d:ℝ)*G*(θ*D-2)) : U < log K+1 := by
  obtain ⟨G,d,_,_,v,b,l⟩ := reduce h hd
  exact lt_of_mul_lt_mul_left ((low v b).trans_lt l) (sub_nonneg.mpr b.le)

theorem minimum26 (h : Weighted K (27/50) 3200) : 7853300 < log K+1 :=
  bound h (by norm_num) Scheme13DimensionFloor.all26

theorem minimum145 (h : Weighted K (673/1250) 1000000) : 761160172500/17 < log K+1 :=
  bound h (by norm_num) Scheme13DimensionFloor.all145

end
end Erdos287.Scheme13FreeDimension
