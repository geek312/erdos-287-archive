import Erdos287GapTheory.IntervalMoment
import Erdos287.Scheme10FarRosser
import Erdos287.Scheme10KernelProof

/-! Signed progression sums for the eleven-group sieve. The finite
identities are formulated before substituting the prime indicator. -/
namespace Erdos287.Scheme10Sieve
open Finset Filter Topology Scheme7 Scheme8 Scheme10Kernel
open Scheme10Far (Expansion RosserCut rosser_dominates)
noncomputable section

def primeWeight (k : ℕ) : ℝ := if k.Prime then 1 else 0

def main (E : Expansion) : ℝ :=
  ∑ t ∈ E.rows, E.coef t * ((Nat.primeCounting (E.bound t):ℝ)/(E.modulus t).totient)

def SignedDispersionInput (H : ℕ → ℝ) (E : ℕ → Expansion) : Prop :=
  Tendsto (fun N => ((E N).eval primeWeight - main (E N))/H N) atTop (𝓝 0)

open scoped Classical

/-- The full mass uses unrestricted APs (the presieve can impose a
nonprimitive residue). Its main term involves q, not φ(q). -/
def massMain (E : Expansion) : ℝ :=
  ∑ t ∈ E.rows, E.coef t * ((E.bound t:ℝ)/E.modulus t)

def variation (E : Expansion) : ℝ :=
  ∑ t ∈ E.rows, |E.coef t|

theorem mass_rounding (E : Expansion)
    (ok : ∀ t ∈ E.rows, 1 ≤ E.modulus t ∧ E.residue t < E.modulus t) :
    |E.eval (fun _ => 1) - massMain E| ≤ variation E := by
  unfold Expansion.eval massMain variation
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  refine sum_le_sum fun i hi => ?_
  obtain ⟨hq,hr⟩ := ok i hi
  have ht := Erdos287GapTheory.AffineSieve.LocalModel.class_rounding
    (a := 1) (b := E.bound i + 1) (by omega) hq (E.residue i)
  have eq : ((Ico 1 (E.bound i+1)).filter (fun n => n ≡ E.residue i [MOD E.modulus i])) =
      ((Icc 1 (E.bound i)).filter (fun n => n % E.modulus i = E.residue i)) := by
    ext n
    simp [Nat.ModEq,Nat.mod_eq_of_lt hr]
  rw [eq,Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at ht
  rw [← mul_sub,abs_mul,sum_const,nsmul_eq_mul,mul_one]
  exact mul_le_of_le_one_right (abs_nonneg _) ht

variable {m : ℕ}
abbrev Site (m : ℕ) := Fin 11 × Fin m
def line (F : ElevenArray m) (x : Site m) (n : ℕ) :=
  F.slope x.1 x.2 * n + 1

structure Selberg (m N : ℕ) where
  W : ℕ
  positive : 0 < W
  support : Finset (Site m → ℕ)
  coeff : (Site m → ℕ) → ℝ
  small : ∀ d ∈ support, ∀ x, d x ≤ N

/-- The marked coordinates require divisor one before imposing the
progression identity. With no marks this is the original weight. -/
def square {N : ℕ} (F : ElevenArray m) (Y : Selberg m N) (S : Finset (Site m))
    (n : ℕ) : ℝ :=
  if Y.W ∣ n then
    (∑ d ∈ Y.support, if (∀ x, d x ∣ line F x n) ∧ (∀ x ∈ S, d x = 1)
      then Y.coeff d else 0)^2 else 0

theorem square_nonneg {N : ℕ} (F : ElevenArray m) (Y : Selberg m N)
    (S : Finset (Site m)) (n : ℕ) : 0 ≤ square F Y S n := by
  unfold square
  split
  · exact sq_nonneg _
  · exact le_rfl

private theorem line_gt {N n : ℕ} (F : ElevenArray m) (x : Site m)
    (hn : n ∈ elevenWindow N) : N < line F x n := by
  have hx := Nat.le_mul_of_pos_left n (F.slope_pos x.1 x.2)
  exact (mem_Ioc.mp hn).1.trans_le (hx.trans (Nat.le_succ _))

theorem erase_primes {N n : ℕ} {F : ElevenArray m} (Y : Selberg m N)
    (S : Finset (Site m)) (hn : n ∈ elevenWindow N)
    (hp : ∀ x ∈ S, (line F x n).Prime) :
    square F Y ∅ n = square F Y S n := by
  unfold square
  split
  · congr 1
    apply sum_congr rfl
    intro d hd
    by_cases h : ∀ x, d x ∣ line F x n
    · have one : ∀ x ∈ S, d x = 1 := by
        intro x hx
        exact ((Nat.dvd_prime (hp x hx)).mp (h x)).resolve_right
          ((Y.small d hd x).trans_lt (line_gt F x hn)).ne
      rw [if_pos ⟨h,by simp⟩,if_pos ⟨h,one⟩]
    · rw [if_neg (fun u => h u.1),if_neg (fun u => h u.1)]
  · rfl

private theorem hit_eq (F : ElevenArray m) (n : ℕ) (g : Fin 11) (i : Fin m) :
    (hit F n g i : ℝ) = primeWeight (line F (g,i) n) := by
  unfold hit primeWeight line
  split <;> simp_all

private theorem single {N n : ℕ} (F : ElevenArray m) (Y : Selberg m N)
    (g : Fin 11) (i : Fin m) (hn : n ∈ elevenWindow N) :
    square F Y ∅ n * (hit F n g i : ℝ) =
    square F Y {(g,i)} n * primeWeight (line F (g,i) n) := by
  rw [hit_eq]
  by_cases h : (line F (g,i) n).Prime
  · rw [erase_primes Y {(g,i)} hn (by simpa using h)]
  · simp [primeWeight,h]

theorem pair_majorant {N n : ℕ} (F : ElevenArray m) (Y : Selberg m N)
    (R : RosserCut) (g : Fin 11) (i j : Fin m)
    (hn : n ∈ elevenWindow N) (hD : R.D ≤ N) :
    square F Y ∅ n * (hit F n g i : ℝ) * (hit F n g j : ℝ) ≤
    square F Y {(g,i),(g,j)} n * R.sift (line F (g,j) n) *
      primeWeight (line F (g,i) n) := by
  have hR : primeWeight (line F (g,j) n) ≤ R.sift (line F (g,j) n) :=
    rosser_dominates _ _ (hD.trans (Nat.cast_le.mpr (line_gt _ _ hn).le))
  have hn' (a : Fin m) : 0 ≤ primeWeight (line F (g,a) n) := by
    unfold primeWeight
    split <;> norm_num
  rw [hit_eq,hit_eq]
  have same : square F Y ∅ n * primeWeight (line F (g,i) n) * primeWeight (line F (g,j) n) =
      square F Y {(g,i),(g,j)} n * primeWeight (line F (g,i) n) *
        primeWeight (line F (g,j) n) := by
    by_cases hi : (line F (g,i) n).Prime
    · by_cases hj : (line F (g,j) n).Prime
      · rw [erase_primes Y {(g,i),(g,j)} hn (by simp [hi,hj])]
      · simp [primeWeight,hj]
    · simp [primeWeight,hi]
  rw [same,mul_right_comm]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hR (square_nonneg _ _ _ _)) (hn' i)

/-- The signed AP rows for the three transforms. The order of the
marked sites matters in the upper sieve. -/
structure Rows (m : ℕ) where
  mass : ℕ → Expansion
  first : Fin 11 → Fin m → ℕ → Expansion
  pair : Fin 11 → Fin m → Fin m → ℕ → Expansion
  cut : Fin 11 → Fin m → Fin m → ℕ → RosserCut

/-- Finite congruence obligations. The same coefficients must work
for every test function, independently of primality. -/
structure Transforms (F : ElevenArray m) (Y : ∀ N, Selberg m N) (P : Rows m) : Prop where
  mass : ∀ᶠ N in atTop,
    (∀ t ∈ (P.mass N).rows, 1 ≤ (P.mass N).modulus t ∧
      (P.mass N).residue t < (P.mass N).modulus t) ∧
    ∀ h : ℕ → ℝ, (∑ n ∈ elevenWindow N, square F (Y N) ∅ n * h n) = (P.mass N).eval h
  first : ∀ g i, ∀ᶠ N in atTop,
    (P.first g i N).valid 0 ∧
    ∀ h : ℕ → ℝ, (∑ n ∈ elevenWindow N, square F (Y N) {(g,i)} n * h (line F (g,i) n)) =
      (P.first g i N).eval h
  pair : ∀ g i j, i ≠ j → ∀ᶠ N in atTop,
    (P.pair g i j N).valid 0 ∧ (P.cut g i j N).D ≤ N ∧
    ∀ h : ℕ → ℝ, (∑ n ∈ elevenWindow N, square F (Y N) {(g,i),(g,j)} n *
      (P.cut g i j N).sift (line F (g,j) n) * h (line F (g,i) n)) =
        (P.pair g i j N).eval h

/-- Principal sums alone. The last field requires only an upper limit. -/
structure Evaluations (P : Rows m) (H : ℕ → ℝ) (I J C : ℝ) : Prop where
  positive : ∀ᶠ N in atTop, 0 < H N
  mass : Tendsto (fun N => massMain (P.mass N)/H N) atTop (𝓝 1)
  rounding : Tendsto (fun N => variation (P.mass N)/H N) atTop (𝓝 0)
  first : ∀ g i, Tendsto (fun N => main (P.first g i N)/H N) atTop (𝓝 (J/I))
  pair : ∀ g i j, i ≠ j → ∀ d : ℝ, sieveConstant*C/I < d →
    ∀ᶠ N in atTop, main (P.pair g i j N)/H N ≤ d

structure Dispersed (P : Rows m) (H : ℕ → ℝ) : Prop where
  first : ∀ g i, SignedDispersionInput H (P.first g i)
  pair : ∀ g i j, i ≠ j → SignedDispersionInput H (P.pair g i j)

variable {F : ElevenArray m} {Y : ∀ N, Selberg m N} {P : Rows m}
    {H : ℕ → ℝ} {I J C : ℝ}

theorem mass_limit (tr : Transforms F Y P) (ev : Evaluations P H I J C) :
    Tendsto (fun N => (∑ n ∈ elevenWindow N, square F (Y N) ∅ n)/H N) atTop (𝓝 1) := by
  have err : Tendsto (fun N =>
      ((P.mass N).eval (fun _ => 1) - massMain (P.mass N))/H N) atTop (𝓝 0) := by
    have h₁ : Tendsto (fun N => -(variation (P.mass N)/H N)) atTop (𝓝 0) := by
      simpa using ev.rounding.neg
    have b : ∀ᶠ N in atTop,
        |((P.mass N).eval (fun _ => 1) - massMain (P.mass N))/H N| ≤
          variation (P.mass N)/H N := by
      filter_upwards [tr.mass,ev.positive] with N a pos
      rw [abs_div,abs_of_pos pos]
      exact div_le_div_of_nonneg_right (mass_rounding _ a.1) pos.le
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ ev.rounding
      (b.mono fun N h => (abs_le.mp h).1) (b.mono fun N h => (abs_le.mp h).2)
  have r := ev.mass.add err
  rw [add_zero] at r
  apply r.congr'
  filter_upwards [tr.mass] with N a
  rw [← a.2 (fun _ => 1),sub_div,add_sub_cancel]
  simp

theorem sieve_of_signed (tr : Transforms F Y P) (ev : Evaluations P H I J C)
    (dsp : Dispersed P H) :
    SieveAsymptotics F (fun N => square F (Y N) ∅) H I J C := by
  refine ⟨ev.positive.mono (fun N h => ⟨h,fun n _ => square_nonneg _ _ _ _⟩),
    mass_limit tr ev,?_,?_⟩
  · intro g i
    have r := (ev.first g i).add (dsp.first g i)
    rw [add_zero] at r
    apply r.congr'
    filter_upwards [tr.first g i] with N a
    rw [← a.2 primeWeight,sub_div,add_sub_cancel]
    exact congrArg (fun v : ℝ => v/H N) (sum_congr rfl fun n hn => (single F (Y N) g i hn).symm)
  · intro g i j ne d hd
    obtain ⟨u,hu,hud⟩ := exists_between hd
    have err : ∀ᶠ N in atTop,
        ((P.pair g i j N).eval primeWeight - main (P.pair g i j N))/H N < d-u :=
      (dsp.pair g i j ne).eventually (gt_mem_nhds (sub_pos.mpr hud))
    filter_upwards [ev.positive,tr.pair g i j ne,ev.pair g i j ne u hu,err]
      with N pos a mainbound error
    have h : (P.pair g i j N).eval primeWeight/H N ≤ d := by
      rw [sub_div] at error
      linarith
    apply le_trans _ h
    rw [← a.2.2 primeWeight]
    exact div_le_div_of_nonneg_right
      (sum_le_sum fun n hn => pair_majorant F (Y N) _ g i j hn a.2.1) pos.le

theorem finite_of_signed {r : ℕ} (hr : 110000000000 ≤ r)
    {F : ElevenArray (2^r)} {Y : ∀ N, Selberg (2^r) N} {P : Rows (2^r)}
    (tr : Transforms F Y P)
    (ev : Evaluations P H (test (2^r) 0) (test (2^r) 1) (test (2^r) 2))
    (dsp : Dispersed P H) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite :=
  finite_of_product_asymptotics hr (sieve_of_signed tr ev dsp)

end
end Erdos287.Scheme10Sieve
