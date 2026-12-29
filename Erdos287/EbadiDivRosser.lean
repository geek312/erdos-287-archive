import Erdos287.EbadiDivCore

/-! Classical cubic Rosser–Iwaniec weights via decreasing prime prefixes. -/
namespace Erdos287.EbadiDiv
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
noncomputable section
set_option maxHeartbeats 1300000


open scoped Classical

variable {D z : ℝ} {a e f p : ℕ} {upper : Bool}

def largest (n : ℕ) := n.primeFactors.sup id

/-- Includes the prime at the end of the prefix. -/
def primePrefix (n p : ℕ) := n.primeFactors.filter (p ≤ ·)

def tested (upper : Bool) (i : ℕ) : Prop := i % 2 = if upper then 1 else 0

def cubic (upper : Bool) (D : ℝ) (n p : ℕ) : Prop :=
  tested upper (primePrefix n p).card →
  (↑(∏ q ∈ primePrefix n p, q):ℝ)*p^2 < D

def allowed (upper : Bool) (D z : ℝ) (n : ℕ) : Prop :=
  (n:ℝ) ≤ D ∧ ∀ p ∈ n.primeFactors, (p:ℝ) < z ∧ cubic upper D n p

/-- The Möbius factor enforces squarefreeness and supplies the sign. -/
def rosser (upper : Bool) (D z : ℝ) (n : ℕ) : ℤ :=
  if allowed upper D z n then μ n else 0

def delta (upper : Bool) (D z : ℝ) (a f : ℕ) : ℤ :=
  ∑ e ∈ a.divisors, rosser upper D z (e*f)

theorem largest_bound (hp : p ∈ a.primeFactors) : p ≤ largest a :=
  le_sup (f := id) hp

theorem largest_pos (ha : 1 < a) : 0 < largest a :=
  (Nat.minFac_prime ha.ne').pos.trans_le (largest_bound
    (Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime ha.ne',Nat.minFac_dvd _,by omega⟩))

theorem large_coprime (ne : e ≠ 0) (rough : Rough (largest e) f) : e.Coprime f := by
  apply Nat.coprime_of_dvd
  intro p hp ep fp
  exact (rough p hp fp).not_ge (Nat.cast_le.mpr (largest_bound
    (Nat.mem_primeFactors.mpr ⟨hp,ep,ne⟩)))

theorem unchanged_prefix (ne : e ≠ 0) (nf : f ≠ 0) (rough : Rough (largest e) f)
    (pf : p ∈ f.primeFactors) : primePrefix (e*f) p = primePrefix f p := by
  obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp pf
  have large : largest e < p := Nat.cast_lt.mp (rough p pr dv)
  unfold primePrefix
  rw [Nat.primeFactors_mul ne nf]
  ext q
  simp only [mem_filter,mem_union]
  exact ⟨fun h => ⟨h.1.resolve_left (fun u => (large.trans_le h.2).not_ge (largest_bound u)),h.2⟩,
    fun h => ⟨Or.inr h.1,h.2⟩⟩

theorem append_criterion (ne : e ≠ 0) (nf : f ≠ 0) (rough : Rough (largest e) f)
    (ez : (largest e:ℝ) < z) :
    allowed upper D z (e*f) ↔ allowed upper D z f ∧
      (↑(e*f):ℝ) ≤ D ∧ ∀ p ∈ e.primeFactors, cubic upper D (e*f) p := by
  have keep (p) (pf : p ∈ f.primeFactors) :
      cubic upper D (e*f) p ↔ cubic upper D f p := by
    unfold cubic
    rw [unchanged_prefix ne nf rough pf]
  unfold allowed
  rw [Nat.primeFactors_mul ne nf]
  constructor
  · rintro ⟨le,test⟩
    refine ⟨⟨(Nat.cast_le.mpr (Nat.le_mul_of_pos_left f (Nat.pos_of_ne_zero ne))).trans le,?_⟩,
      le,fun p pe => (test p (mem_union_left _ pe)).2⟩
    intro p pf
    have old := test p (mem_union_right _ pf)
    exact ⟨old.1,(keep p pf).mp old.2⟩
  rintro ⟨⟨_,old⟩,le,new⟩
  refine ⟨le,fun p h => ?_⟩
  rcases mem_union.mp h with pe|pf
  · exact ⟨(Nat.cast_le.mpr (largest_bound pe)).trans_lt ez,new p pe⟩
  · exact ⟨(old p pf).1,(keep p pf).mpr (old p pf).2⟩

theorem append_weight (ne : e ≠ 0) (nf : f ≠ 0) (rough : Rough (largest e) f)
    (ez : (largest e:ℝ) < z) (le : (↑(e*f):ℝ) ≤ D)
    (new : ∀ p ∈ e.primeFactors, cubic upper D (e*f) p) :
    rosser upper D z (e*f) = μ e * rosser upper D z f := by
  have eq : allowed upper D z (e*f) ↔ allowed upper D z f :=
    (append_criterion ne nf rough ez).trans ⟨And.left,fun h => ⟨h,le,new⟩⟩
  simp only [rosser,eq,isMultiplicative_moebius.map_mul_of_coprime (large_coprime ne rough),
    mul_ite,mul_zero]

theorem rosser_extraction (ha : 1 < a) (nf : f ≠ 0) (rough : Rough (largest a) f)
    (az : (largest a:ℝ) < z) (small : (f:ℝ) < D/((a:ℝ)*largest a^2))
    (he : e ∈ a.divisors) :
    rosser upper D z (e*f) = μ e * rosser upper D z f := by
  have na : a ≠ 0 := by omega
  have ep := Nat.pos_of_mem_divisors he
  have ea := Nat.dvd_of_mem_divisors he
  have le : largest e ≤ largest a := Finset.sup_le fun _ hp => largest_bound
    (Nat.primeFactors_mono ea na hp)
  have high : 1 ≤ (largest a:ℝ) := by exact_mod_cast largest_pos ha
  have pos : 0 < (a:ℝ) := by exact_mod_cast (by omega : 0 < a)
  have ub : (↑(e*f):ℝ)*largest a^2 < D := by
    have b := (lt_div_iff₀ (by positivity : (0:ℝ) < a*largest a^2)).mp small
    have low : (e:ℝ) ≤ a := Nat.cast_le.mpr (Nat.le_of_dvd (by omega) ea)
    rw [Nat.cast_mul,mul_comm (e:ℝ),mul_assoc]
    exact lt_of_le_of_lt (by gcongr) b
  refine append_weight ep.ne' nf (fun p hp pf => (Nat.cast_le.mpr le).trans_lt
    (rough p hp pf)) ((Nat.cast_le.mpr le).trans_lt az)
    ((le_mul_of_one_le_right (by positivity) (one_le_pow₀ high)).trans ub.le) ?_
  intro p pe _
  have dv : (∏ q ∈ primePrefix (e*f) p, q) ∣ e*f :=
    dvd_trans (prod_dvd_prod_of_subset _ _ (fun q : ℕ => q) (filter_subset _ _)) (rad_dvd _)
  have low := Nat.le_of_dvd (Nat.mul_pos ep (Nat.pos_of_ne_zero nf)) dv
  have pl := (largest_bound pe).trans le
  exact lt_of_le_of_lt (by gcongr) ub

/-- The full Buchstab boundary, valid for either sign and without a squarefree
restriction on a or f. The cutoff on a includes the case f = 1. -/
theorem rosser_buchstab_boundary (upper : Bool) (ha : 1 < a) (nf : f ≠ 0)
    (rough : Rough (largest a) f) (az : (largest a:ℝ) < z)
    (small : (f:ℝ) < D/((a:ℝ)*largest a^2)) : delta upper D z a f = 0 := by
  unfold delta
  calc
    _ = ∑ e ∈ a.divisors, μ e * rosser upper D z f :=
      sum_congr rfl fun _ he => rosser_extraction ha nf rough az small he
    _ = 0 := by rw [← sum_mul,moebius_sum_zero ha,zero_mul]

end
end Erdos287.EbadiDiv
