import Erdos287.Scheme17PruneMesh

namespace Erdos287.Scheme17Prune
open Finset Real Filter Scheme11Grouped Scheme13LabelResidue Scheme13RationalShift
open Scheme13RootReindex Scheme13Mertens Scheme15Poly Scheme15Spectral Scheme16Div
open Scheme12AuxModel (Sites)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
variable {k : ℕ} {B : Sites (Fin k) → ℕ} {P X : ℕ} {V : Finset (ℕ × ℕ)}
  {α β t : ℝ} {g : (ℕ × ℕ) → ℝ} {f : ℕ → ℝ}

def productAt (B : Sites (Fin k) → ℕ) (i : ℕ) :=
  ∏ a, (B a * i + B none)

theorem product_pos (fix : 2 ≤ B none * P) (i : ℕ) : 0 < productAt B i := by
  have p : 0 < B none := Nat.pos_of_mul_pos_right (by omega : 0 < B none*P)
  exact prod_pos fun _ _ => by omega

theorem root_support (good : GoodRoots B none (some none) P X α V g)
    (fix : 2 ≤ B none * P)
    {w : ℕ × ℕ} (hw : w ∈ V) {i : ℕ} (ok : i+1 ≡ w.2 [MOD w.1]) :
    w.1 ∣ productAt B i := by
  have root := (good w hw).1
  apply (Nat.prod_primeFactors_of_squarefree root.1) ▸
    ((Nat.prod_primeFactors_dvd_iff (product_pos fix i).ne').mpr ?_)
  intro p hp
  obtain ⟨a,_,_,u⟩ := root.2.2.2.2 p hp
  have m := ok.of_dvd (Nat.dvd_of_mem_primeFactors hp)
  have eq : shifted (B none) (B a) p (i+1) := ((m.mul_left _).add_right _).trans u
  rw [shifted_dvd (by omega),Nat.add_sub_cancel] at eq
  exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
    eq.trans (dvd_prod_of_mem (fun a => B a * i+B none) (mem_univ a)),(product_pos fix i).ne'⟩

def active (B : Sites (Fin k) → ℕ) (P : ℕ) (α t : ℝ) (X : ℕ) (i : ℕ)
    (w : ℕ × ℕ) (r : ℕ) : Prop :=
  ¬ (r:ℝ) < (X:ℝ)^((1:ℝ)/2-Scheme15Poly.i α t) ∧
  r.Coprime (B none * P) ∧ r.Coprime w.1 ∧
  i+1 ≡ 1 [MOD B none * P] ∧ i+1 ≡ w.2 [MOD w.1] ∧
  shifted (B none) (B (some none)) r (i+1)

def terms (B : Sites (Fin k) → ℕ) (P X : ℕ) (V : Finset (ℕ × ℕ))
    (β α t : ℝ) (i : ℕ) :=
  (V ×ˢ Icc 1 ⌊level β X⌋₊).filter fun v => active B P α t X i v.1 v.2

def entry (B : Sites (Fin k) → ℕ) (P X : ℕ) (V : Finset (ℕ × ℕ))
    (g : (ℕ × ℕ) → ℝ) (β : ℝ) (f : ℕ → ℝ) (α t : ℝ) (i : ℕ) :=
  ∑ v ∈ terms B P X V β α t i, g v.1 * f v.2 * hb X (i+1)

theorem entry_bound (fix : 2 ≤ B none * P) (good : GoodRoots B none (some none) P X α V g)
    (main : MainWeight (level β X) f) {i : ℕ} (u : i < X) (t : ℝ) :
    |entry B P X V g β f α t i| ≤ ((productAt B i).divisors.card:ℝ)^4 * log X := by
  let T := terms B P X V β α t i
  let D := (productAt B i).divisors
  have nz := (product_pos fix i).ne'
  have left (v : (ℕ × ℕ) × ℕ) (h : v ∈ T) : v.1 ∈ V :=
    (mem_product.mp (mem_filter.mp h).1).1
  have right (v : (ℕ × ℕ) × ℕ) (h : v ∈ T) : v.1.1 ∣ productAt B i :=
    root_support good fix (left v h) (mem_filter.mp h).2.2.2.2.2.1
  have bound : T.card ≤ D.card*D.card := by
    rw [←card_product]
    apply card_le_card_of_injOn (fun v => (v.1.1,v.2))
    · intro v h
      have dv := (mem_filter.mp h).2.2.2.2.2.2
      rw [shifted_dvd (by omega),Nat.add_sub_cancel] at dv
      exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨right v h,nz⟩,
        Nat.mem_divisors.mpr ⟨dv.trans (dvd_prod_of_mem (fun a => B a*i+B none)
          (mem_univ (some none))),nz⟩⟩
    · rintro ⟨⟨q,a⟩,r⟩ h ⟨⟨q',b⟩,r'⟩ h' eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      have ma := (mem_filter.mp h).2.2.2.2.2.1
      have mb := (mem_filter.mp h').2.2.2.2.2.1
      have ab := (ma.symm.trans mb).eq_of_lt_of_lt (good _ (left _ h)).1.2.2.1
        (good _ (left _ h')).1.2.2.1
      exact congrArg (fun x => ((_,x),_)) ab
  have hx : 0 ≤ log X := log_nonneg (by exact_mod_cast (show 1≤X by omega))
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b:=∑ _ ∈ T, (D.card:ℝ)^2 * log X)
  · apply sum_le_sum
    intro v h
    have hr := mem_Icc.mp (mem_product.mp (mem_filter.mp h).1).2
    have a := Scheme16Root.weight_one main v.2 hr.1 ((Nat.cast_le.mpr hr.2).trans
      (Nat.floor_le (by unfold level;positivity)))
    have b : |g v.1| ≤ (D.card:ℝ)^2 := (good _ (left v h)).2.2.trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _)
        (Nat.cast_le.mpr (card_le_card (Nat.divisors_subset_of_dvd nz (right v h)))) 2)
    rw [abs_mul,abs_mul,hb_eq u,abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact mul_le_mul ((mul_le_of_le_one_right (abs_nonneg _) a).trans b)
      (ArithmeticFunction.vonMangoldt_le_log.trans
        (log_le_log (by positivity) (Nat.cast_le.mpr u))) ArithmeticFunction.vonMangoldt_nonneg
      (by positivity)
  rw [sum_const,nsmul_eq_mul]
  have b : (T.card:ℝ) ≤ (D.card:ℝ)*D.card := by exact_mod_cast bound
  exact (mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ (D.card:ℝ)^2*log X)).trans_eq
    (by unfold D;ring)

end
end Erdos287.Scheme17Prune

