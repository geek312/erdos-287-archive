import Erdos287.Scheme10SieveReduction
import Erdos287GapTheory.Distribution.BombieriVinogradov

/-! Remove the low-modulus part of a signed expansion unconditionally.
The coefficient budget is per endpoint and modulus. No sum over the
upper strip is majorized by its absolute variation. -/
namespace Erdos287.Scheme10Signed
open Finset Filter Real Erdos287GapTheory ElliottHalberstamConjecture
open Scheme10Far (Expansion)
open Scheme10Sieve (main primeWeight)
open scoped Topology Classical
noncomputable section

def row (T : Expansion) (t : ℕ) : ℝ :=
  T.coef t * ((∑ k ∈ (Icc 1 (T.bound t)).filter
    (fun k => k % T.modulus t = T.residue t), primeWeight k) -
    (Nat.primeCounting (T.bound t):ℝ)/(T.modulus t).totient)

theorem row_sum (T : Expansion) :
    T.eval primeWeight - main T = ∑ t ∈ T.rows, row T t := by
  unfold Expansion.eval main row
  rw [← sum_sub_distrib]
  simp only [mul_sub]

theorem prime_count_row {x q a : ℕ} (ha : a < q) (hc : a.Coprime q) :
    (∑ k ∈ (Icc 1 x).filter (fun k => k%q=a), primeWeight k) =
      ((Nat.primeCountingMod x q (ZMod.unitOfCoprime a hc)):ℝ) := by
  unfold primeWeight Nat.primeCountingMod
  rw [sum_boole,ZMod.coe_unitOfCoprime]
  congr 2
  ext k
  simp only [mem_filter,mem_Icc,mem_range,ZMod.natCast_eq_natCast_iff,Nat.ModEq,
    Nat.mod_eq_of_lt ha]
  constructor
  · rintro ⟨⟨⟨_,h⟩,r⟩,p⟩
    exact ⟨by omega,p,r⟩
  · rintro ⟨l,p,r⟩
    exact ⟨⟨⟨p.pos,by omega⟩,r⟩,p⟩

theorem row_bound (T : Expansion) (v : T.valid 0) {t : ℕ} (ht : t ∈ T.rows) :
    |row T t| ≤ |T.coef t| * E (T.bound t) (T.modulus t) := by
  obtain ⟨_,hq,ha,hc⟩ := v _ ht
  let : NeZero (T.modulus t) := ⟨by omega⟩
  unfold row
  rw [abs_mul,prime_count_row ha hc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact le_ciSup (Finite.bddAbove_range (fun z : (ZMod (T.modulus t))ˣ =>
    |((T.bound t).primeCountingMod (T.modulus t) z:ℝ) -
      ((T.bound t).primeCounting:ℝ) / (T.modulus t).totient|)) _

def low (T : Expansion) (t : ℕ) : Prop := T.modulus t ≤ ⌊(T.bound t:ℝ)^(49/100:ℝ)⌋₊
def smallRows (T : Expansion) := T.rows.filter (low T)
def bucket (T : Expansion) (x : ℕ) := (smallRows T).filter (fun t => T.bound t = x)
def endpoints (T : Expansion) := (smallRows T).image T.bound
def envelope (T : Expansion) (V : ℕ → ℝ) : Prop :=
  ∀ x ∈ endpoints T, 2 < x ∧ 0 ≤ V x ∧
    ∀ q ∈ Icc 1 ⌊(x:ℝ)^(49/100:ℝ)⌋₊,
      ∑ t ∈ (bucket T x).filter (fun t => T.modulus t = q), |T.coef t| ≤ V x

def budget (T : Expansion) (V : ℕ → ℝ) (A : ℝ) :=
  ∑ x ∈ endpoints T, V x * (x / (log x)^A)

set_option maxHeartbeats 1200000 in
theorem low_bound {A : ℝ} (ha : 0 < A) :
    ∃ C > (0:ℝ), ∀ T : Expansion, T.valid 0 → ∀ V, envelope T V →
      |∑ t ∈ smallRows T, row T t| ≤ C * budget T V A := by
  obtain ⟨C,hc,bv⟩ := primeCountingBV (49/100) (by norm_num) A ha
  refine ⟨C,hc,?_⟩
  intro T v V hv
  refine (abs_sum_le_sum_abs ..).trans ?_
  have mem : ∀ t ∈ smallRows T, T.bound t ∈ endpoints T :=
    fun t ht => mem_image_of_mem _ ht
  rw [← sum_fiberwise_of_maps_to mem, budget,mul_sum]
  apply sum_le_sum
  intro x hx
  obtain ⟨hx2,hvx,hqv⟩ := hv x hx
  let Q := Icc 1 ⌊(x:ℝ)^(49/100:ℝ)⌋₊
  have mq : ∀ t ∈ bucket T x, T.modulus t ∈ Q := by
    intro t ht
    obtain ⟨l,h⟩ := mem_filter.mp ht
    obtain ⟨r,s⟩ := mem_filter.mp l
    exact mem_Icc.mpr ⟨(v t r).2.1,by rw [← h]; exact s⟩
  change (∑ t ∈ bucket T x, |row T t|) ≤ _
  rw [← sum_fiberwise_of_maps_to mq]
  calc
    _ ≤ (∑ q ∈ Q, V x * E x q) := by
      apply sum_le_sum
      intro q hq
      have hq1 := (mem_Icc.mp hq).1
      let : NeZero q := ⟨by omega⟩
      have nn : 0 ≤ E x q := (abs_nonneg _).trans (le_ciSup
        (Finite.bddAbove_range (fun z : (ZMod q)ˣ =>
        |(x.primeCountingMod q z:ℝ) - (x.primeCounting:ℝ) / q.totient|)) 1)
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (hqv q hq) nn)
      rw [sum_mul]
      refine sum_le_sum fun t ht => ?_
      obtain ⟨r,s⟩ := mem_filter.mp ht
      obtain ⟨a,b⟩ := mem_filter.mp r
      rw [← b,← s]
      exact row_bound T v (mem_filter.mp a).1
    _ ≤ V x * (C*x/(log x)^A) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (bv x hx2) hvx
    _ = _ := by ring

def upper (b δ : ℝ) (T : Expansion) (t : ℕ) : Prop :=
  T.modulus t ≤ ⌊(T.bound t:ℝ)^(b+2*δ)⌋₊

def SignedDispersionInput (b δ : ℝ) (H : ℕ → ℝ) (T : ℕ → Expansion) : Prop :=
  Tendsto (fun N =>
    (∑ t ∈ (T N).rows.filter (fun t => ¬ low (T N) t ∧ upper b δ (T N) t),
      row (T N) t) / H N) atTop (𝓝 0)

theorem full_of_upper {A b δ : ℝ} {H : ℕ → ℝ} {T : ℕ → Expansion} {V : ℕ → ℕ → ℝ}
    (ha : 0 < A)
    (ok : ∀ᶠ N in atTop, 0 < H N ∧ (T N).valid 0 ∧ envelope (T N) (V N) ∧
      ∀ t ∈ (T N).rows, upper b δ (T N) t)
    (cost : Tendsto (fun N => budget (T N) (V N) A / H N) atTop (𝓝 0))
    (top : SignedDispersionInput b δ H T) :
    Scheme10Sieve.SignedDispersionInput H T := by
  obtain ⟨C,_,h⟩ := low_bound ha
  have small : Tendsto (fun N => (∑ t ∈ smallRows (T N), row (T N) t)/H N)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have lim := cost.const_mul C
    rw [mul_zero] at lim
    apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ lim
    filter_upwards [ok] with N hn
    simp only [abs_div,abs_of_pos hn.1,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (h _ hn.2.1 _ hn.2.2.1) hn.1.le
  unfold SignedDispersionInput at top
  have join := small.add top
  rw [add_zero] at join
  apply join.congr'
  filter_upwards [ok] with N hn
  have seteq : (T N).rows.filter (fun t => ¬ low (T N) t ∧ upper b δ (T N) t) =
      (T N).rows.filter (fun t => ¬ low (T N) t) := by
    ext t; simp only [mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,hn.2.2.2 t h.1⟩⟩
  simp only [row_sum,seteq,← add_div,smallRows,sum_filter_add_sum_filter_not]
open Scheme10Sieve (Rows Selberg Transforms Evaluations Dispersed square)
open Scheme7 Scheme8 Scheme10Kernel
variable {m : ℕ}

def marked (P : Rows m) (T : ℕ → Expansion) : Prop :=
  (∃ g i, T = P.first g i) ∨ (∃ g i j, i ≠ j ∧ T = P.pair g i j)

/-- A support and variation condition on the actual rows. The exponent
must cover the transformed moduli including any fixed presieving factors. -/
def Admissible (b δ : ℝ) (H : ℕ → ℝ) (P : Rows m) : Prop :=
  ∀ T, marked P T → ∃ A > (0:ℝ), ∃ V : ℕ → ℕ → ℝ,
    (∀ᶠ N in atTop, 0 < H N ∧ (T N).valid 0 ∧ envelope (T N) (V N) ∧
       ∀ t ∈ (T N).rows, upper b δ (T N) t) ∧
    Tendsto (fun N => budget (T N) (V N) A / H N) atTop (𝓝 0)

variable {b δ : ℝ} {H : ℕ → ℝ} {P : Rows m}

theorem remove_small_moduli (ad : Admissible b δ H P)
    (dsp : ∀ T, marked P T → SignedDispersionInput b δ H T) :
    Dispersed P H := by
  have each (T) (h : marked P T) : Scheme10Sieve.SignedDispersionInput H T := by
    obtain ⟨_,ha,_,ok,cost⟩ := ad T h
    exact full_of_upper ha ok cost (dsp T h)
  exact ⟨fun g i => each _ (.inl ⟨g,i,rfl⟩),
    fun g i j ne => each _ (.inr ⟨g,i,j,ne,rfl⟩)⟩

theorem sieve_of_upper_strip {F : ElevenArray m} {Y : ∀ N, Selberg m N} {I J C : ℝ}
    (tr : Transforms F Y P) (ev : Evaluations P H I J C)
    (ad : Admissible b δ H P)
    (dsp : ∀ T, marked P T → SignedDispersionInput b δ H T) :
    SieveAsymptotics F (fun N => square F (Y N) ∅) H I J C :=
  Scheme10Sieve.sieve_of_signed tr ev (remove_small_moduli ad dsp)

theorem finite_of_upper_strip {r : ℕ} (hr : 110000000000 ≤ r)
    {F : ElevenArray (2^r)} {Y : ∀ N, Selberg (2^r) N} {R : Rows (2^r)}
    (tr : Transforms F Y R)
    (ev : Evaluations R H (test (2^r) 0) (test (2^r) 1) (test (2^r) 2))
    (ad : Admissible b δ H R)
    (dsp : ∀ T, marked R T → SignedDispersionInput b δ H T) :
    {M : ℕ | ExceptionalMax M}.Finite ∧ {k : ℕ | ExceptionalArity k}.Finite :=
  finite_of_product_asymptotics hr (sieve_of_upper_strip tr ev ad dsp)

end
end Erdos287.Scheme10Signed
