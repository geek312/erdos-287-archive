import verification.Scheme13GroupLabels

/-! A single uniform estimate for von Mangoldt in rational split classes.
The main weight is independent of the vector of root labels. -/
namespace Erdos287.Scheme13RootSum
open Finset Real Erdos287GapTheory.AffineSieve LocalModel Scheme10Far Scheme11Grouped
open Scheme12AuxRows Scheme13Packets Scheme13SignedRows Scheme13MangoldtRows
open Scheme13VectorWeight Scheme13Mertens Scheme13SignedLimit Scheme13Decompose
open Scheme13Slack
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → ℕ}
  {P T L U t N X J K : ℕ} {d e : ι → ℕ} {i j : ι} {R : RosserCut}
  {l : (ι → ℕ) → ℝ} {b β δ α H : ℝ}

open Scheme13GroupLabels Filter
open Scheme13Limits (cut)

def RootBound (A : ι → ℕ) (i j : ι) (P : ℕ) (β α : ℝ) (a X : ℕ) : Prop :=
  ∀ (V : Finset (ι → ℕ)) (g : (ι → ℕ) → ℝ) (D : ℝ) (f : ℕ → ℝ),
    (∀ v ∈ V, Label P i j v ∧ (q v:ℝ) ≤ level α X ∧ |g v| ≤ ((q v).divisors.card:ℝ)^2) →
    1 ≤ D → D ≤ level β X →
    (∀ t, f t ≠ 0 → Squarefree t ∧ (t:ℝ) ≤ D) →
    EverySplit (level β X) f →
    |total A i j P X V g D f| ≤ (X:ℝ)/(log X)^a

def RootEstimate (A : ι → ℕ) (i j : ι) (P : ℕ) (β α : ℝ) (a : ℕ) :=
  ∀ᶠ X in atTop, RootBound A i j P β α a X

theorem trunc {a c : ℝ} (h : |a| ≤ c*H^2) :
    |a/H^2| ≤ c ∨ H = 0 := by
  by_cases e : H = 0
  · exact Or.inr e
  · left
    rw [abs_div,abs_of_nonneg (sq_nonneg H)]
    exact (div_le_iff₀ (sq_pos_of_ne_zero e)).mpr h

theorem charge (hX : RootBound A i j P β α (K+1+(3*J+4)) X)
    (hD : R.D ≤ level β X) (ha : ((T:ℝ)^2) ≤ level α X)
    (hl : ∀ r ∈ marked T P i j, |l r| ≤ H)
    (sp : EverySplit (level β X) (fun t => aggregate R K t / budget J (level β X))) :
    |bill A i j P T l R K X| ≤
      (H^2 * budget J (level β X)) * ((X:ℝ)/(log X)^(K+1+(3*J+4))) := by
  let c := budget J (level β X)
  have cp : 0 < c := budget_pos _ _
  let V := labels T P i j
  let g (v : ι → ℕ) := gamma T P i j l v / H^2
  let f (t : ℕ) := aggregate R K t / c
  have law (v : ι → ℕ) (hv : v ∈ V) :
      Label P i j v ∧ (q v:ℝ) ≤ level α X ∧ |g v| ≤ ((q v).divisors.card:ℝ)^2 := by
    obtain ⟨a,b⟩ := data hv
    refine ⟨a,le_trans ?_ ha,?_⟩
    · exact_mod_cast b
    · rcases trunc (gamma_bound a hl) with h|h
      · exact h
      · simp [g,h]
  have u := hX V g R.D f law R.level.le hD (fun t ht => by
    have e := contraction_support R K (t:=t) (fun e => ht (by simp [f,e]))
    exact ⟨e.1,e.2.le⟩) sp
  have eq : bill A i j P T l R K X = (H^2*c)*total A i j P X V g R.D f := by
    rw [bill,total,total,Finset.mul_sum]
    refine sum_congr rfl fun v hv => ?_
    by_cases hz : H = 0
    · have b := gamma_bound (data hv).1 hl
      rw [hz,zero_pow (by decide : 2 ≠ 0),mul_zero,abs_nonpos_iff] at b
      simp [hz,b]
    unfold g f
    simp only [Finset.mul_sum]
    exact sum_congr rfl fun t _ => by field_simp
  rw [eq,abs_mul,abs_of_nonneg (show 0 ≤ H^2*c by positivity)]
  exact mul_le_mul_of_nonneg_left u (by positivity)

omit [Fintype ι] [DecidableEq ι] in
theorem charge_scale {A B U L : ℝ} {m n : ℕ} (h : A ≤ 10^m*L^m)
    (hp : 0 < L) (u : 0 ≤ U) :
    B^2*A*(U/L^(n+m)) ≤ 10^m*(B^2*(U/L^n)) := by
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (sq_nonneg B))
    (div_nonneg u (pow_nonneg hp.le (n+m)))).trans_eq
  rw [pow_add]
  field_simp

theorem estimate (hX : RootBound A i j P β α (K+1+(3*J+4)) X)
    (hN : 1 ≤ (N:ℝ)) (hx : N ≤ X) (h2 : 2 ≤ (X:ℝ)) (hlog : 1 ≤ log X)
    (hb : 0 < b) (hβ : b < β) (hβ' : β ≤ 1) (hj : b ≤ (β-b)*J)
    (hd : 0 < δ) (ha : 2*δ ≤ α) (h : 2 ≤ level b N)
    (hl : ∀ r ∈ marked (cut δ N) P i j, |l r| ≤ H) :
    |bill A i j P (cut δ N) l (upperCut P N b) K X| ≤
      10^(3*J+4)*(H^2*((X:ℝ)/(log X)^(K+1))) := by
  have h1 : 1 ≤ (X:ℝ) := by linarith only [h2]
  have le : (upperCut P N b).D ≤ level β X := by
    rw [upperCut_level h]
    exact (Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ N)
      (by exact_mod_cast hx : (N:ℝ) ≤ X) hb.le).trans
      (Real.rpow_le_rpow_of_exponent_le h1 hβ.le)
  have a := charge (J:=J) (K:=K) (l:=l) hX le (small_labels hN hx hd ha) hl (Scheme13Slack.split P K hN hx hb hβ hj h)
  have bb : level β X ≤ X := by
    simpa only [level,Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h1 hβ'
  have hp : 0 < log X := by linarith only [hlog]
  have v := budget_le J h2 hlog (by unfold level; positivity) bb
  exact a.trans (charge_scale v hp (Nat.cast_nonneg X))

end
end Erdos287.Scheme13RootSum
