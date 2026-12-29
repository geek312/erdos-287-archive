import verification.Scheme13GroupGram
import verification.Scheme13FirstGroups

/-! Minimizing the necessary logarithmic dimension over all integral
group counts, independent of the choice of continuous simplex test. -/
namespace Erdos287.Scheme13DimensionFloor
open Finset Real Erdos287GapTheory.Maynard.Cube Scheme13CriticalDual
open Scheme13BoxInner Scheme13GroupGram Scheme13SimplexUpper
noncomputable section
set_option maxHeartbeats 2100000
variable {G d m K : ℕ} {b δ θ : ℝ} {f : V K → ℝ} {x : Fin G → ℝ}

theorem geometry (h : Capacity (exp 1) x d) : 10000*G ≤ 37183*d := by
  have u := upper (exp_pos 1).le h
  have v : 1+exp 1 ≤ 37183/10000 := by linarith only [exp_one_lt_d9]
  exact_mod_cast (show (10000:ℝ)*G ≤ 37183*d by linarith only [u,mul_le_mul_of_nonneg_right v (Nat.cast_nonneg (α:=ℝ) d)])

theorem all26 (h : 10000*G ≤ 37183*d) (lo : 2*(d:ℝ) < 27/50*G) :
    (27/50*G-2*(d:ℝ))*7853300 ≤ (d:ℝ)*G*(27/50*3200-2) := by
  have u : 100*d < 27*G := by exact_mod_cast (show 100*(d:ℝ) < 27*G by linarith)
  by_cases e : d < 10
  · obtain ⟨rfl,rfl⟩ : d = 7 ∧ G = 26 := by
      have r := Scheme13FirstGroups.farey (d:=d) (G:=G) (a:=11) (b:=3) (u:=15) (v:=4)
        (by decide) (by omega) (by omega)
      have m : 7 ≤ d := r.2
      interval_cases d <;> omega
    norm_num
  · have q : (10000:ℝ)*G ≤ 37183*d := by exact_mod_cast h
    have t : 10 ≤ (d:ℝ) := by exact_mod_cast (le_of_not_gt e)
    linarith only [q,Nat.cast_nonneg (α:=ℝ) G,
      mul_le_mul_of_nonneg_right t (Nat.cast_nonneg (α:=ℝ) G)]

theorem all145 (h : 10000*G ≤ 37183*d) (lo : 2*(d:ℝ) < 673/1250*G) :
    (673/1250*G-2*(d:ℝ))*(761160172500/17) ≤ (d:ℝ)*G*(673/1250*1000000-2) := by
  have u : 2500*d < 673*G := by exact_mod_cast (show 2500*(d:ℝ) < 673*G by linarith)
  by_cases e : d < 44
  · obtain ⟨rfl,rfl⟩ : d = 39 ∧ G = 145 := by
      have r := Scheme13FirstGroups.farey (d:=d) (G:=G) (a:=26) (b:=7) (u:=119) (v:=32)
        (by decide) (by omega) (by omega)
      have m : 39 ≤ d := r.2
      interval_cases d <;> omega
    norm_num
  · have q : (10000:ℝ)*G ≤ 37183*d := by exact_mod_cast h
    have t : 44 ≤ (d:ℝ) := by exact_mod_cast (le_of_not_gt e)
    linarith only [q,Nat.cast_nonneg (α:=ℝ) G,
      mul_le_mul_of_nonneg_right t (Nat.cast_nonneg (α:=ℝ) G)]

def Required (K : ℕ) (θ D : ℝ) :=
  ∃ (G d m : ℕ) (z : (Fin G × Fin m) ≃ Fin K) (x : Fin G → ℝ) (b δ : ℝ)
    (f : V K → ℝ), 2 ≤ K ∧ 0 < G ∧ 0 < d ∧ Capacity (exp 1) x d ∧
      0 < δ ∧ 2*δ ≤ b ∧ b ≤ θ ∧ D*δ ≤ 1 ∧ Continuous f ∧ Vanish δ f ∧
      0 < dot δ f f ∧ Pass d δ b f z

theorem bound {D U : ℝ} (h : Required K θ D) (hd : 4 ≤ D)
    (low : ∀ {G d : ℕ}, 10000*G ≤ 37183*d → 2*(d:ℝ) < θ*G →
      (θ*G-2*(d:ℝ))*U ≤ (d:ℝ)*G*(θ*D-2)) : U < log K+1 := by
  obtain ⟨G,d,m,z,x,b,δ,f,hk,hg,dp,cap,hδ,hb,ht,hD,hf,hz,hi,pass⟩ := h
  have q := geometry cap
  have u : δ*G ≤ d := by
    have b₁ : 4*δ ≤ 1 := le_trans (mul_le_mul_of_nonneg_right hd hδ.le) hD
    have b₂ : G ≤ 4*d := by omega
    have b₃ : (G:ℝ) ≤ 4*d := by exact_mod_cast b₂
    linarith only [b₃,mul_le_mul_of_nonneg_right b₁ (Nat.cast_nonneg (α:=ℝ) G)]
  obtain ⟨lo,t⟩ := dimension z hk hg dp hδ hb ht hD u hf hz hi pass
  exact lt_of_mul_lt_mul_left ((low q lo).trans_lt t) (sub_pos.mpr lo).le

theorem minimum26 (h : Required K (27/50) 3200) : 7853300 < log K + 1 :=
  bound h (by norm_num) all26

theorem minimum145 (h : Required K (673/1250) 1000000) :
    761160172500/17 < log K + 1 := bound h (by norm_num) all145

end
end Erdos287.Scheme13DimensionFloor
