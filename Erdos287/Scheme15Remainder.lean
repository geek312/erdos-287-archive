import Erdos287.Scheme15Rates
import Erdos287.Scheme15RowCoverage
import Erdos287.Scheme15SmoothLists
namespace Erdos287.Scheme15Completion
open Real Filter Finset Scheme14 Scheme14Digit Scheme14Completion
noncomputable section
set_option maxHeartbeats 1300000
variable {M n C B : ℕ} {F S A₀ A₁ P : Finset ℕ}

open Scheme15Row

theorem selected_dvd {U : ℕ → Finset ℕ}
    (u : Lists A₀ M (cut M) (Nat.sqrt M) U)
    (sel : Selected (cut M) (Nat.sqrt M) U n) :
    n ∣ Nat.lcmUpto (Nat.sqrt M) := by
  obtain ⟨t,lt,up,p,b,hp,e,h⟩ := sel
  obtain _|t := t
  · omega
  exact (site_bound hp e (u _ lt up p b hp e).1 h).1.trans (mono_lcm up)

theorem necessary (d : Completed M A₀) :
    (mass A₀).den ∣ Nat.lcmUpto (Nat.sqrt M) := by
  obtain ⟨A,s,e,_,_,v⟩ := d
  let L := Nat.lcmUpto (Nat.sqrt M)
  have lp : 0 < L := Nat.lcmUpto_pos _
  rw [grid lp]
  refine ⟨(∑ n ∈ A₀ \ A, ((L/n:ℕ):ℤ)) + L,?_⟩
  have eq : mass A₀ = mass (A₀ \ A) + 1 := by
    rw [show mass (A₀ \ A) = mass A₀ - mass A from sum_sdiff_eq_sub s,e,sub_add_cancel]
  rw [eq,mul_add,mul_one,Int.cast_add,Int.cast_sum,Int.cast_natCast]
  congr 1
  unfold mass
  rw [mul_sum]
  apply sum_congr rfl
  intro n hn
  have h : n ∣ L := (v n hn).2
  have np := Nat.pos_of_dvd_of_pos h lp
  rw [Int.cast_natCast,Nat.cast_div h (by positivity),div_eq_mul_inv]

def Remainder (M C : ℕ) (A₀ P : Finset ℕ) : Prop :=
  Rates M C ∧ 1/(C:ℝ) ≤ (mass P:ℝ) ∧ mass P < 1 ∧
  ∃ A₁ ⊆ A₀, (mass A₁).den ∣ Nat.lcmUpto (cut M) ∧ P ⊆ A₁ ∧
    (∀ z ∈ A₀ \ A₁, Safe M A₀ z ∧ z ∣ Nat.lcmUpto (Nat.sqrt M)) ∧
    κ M ≤ ((mass A₁-1:ℚ):ℝ) ∧ ((mass A₁-1:ℚ):ℝ) ≤ 8*κ M

theorem remainder :
    ∃ C : ℕ, ∀ᶠ M : ℕ in atTop, ∀ F, Allowed M F →
    (mass (J M \ F)).den ∣ Nat.lcmUpto (Nat.sqrt M) →
      Remainder M C (J M \ F) (pool M F) := by
  obtain ⟨C,cp,h⟩ := safe_lists
  refine ⟨C,?_⟩
  filter_upwards [base,rates cp,h,budget_loss (budget C),
    eventually_ge_atTop ((4*C*(budget C+1))^2)] with M b rt ok loss big F a den
  obtain ⟨⟨U,u,good⟩,⟨S,sz,prop⟩⟩ := ok F a
  have sub : S ⊆ pool M F := fun z hz => (pool_spec M F z).mpr (prop z hz)
  obtain ⟨lo,hi⟩ := pool_mass b cp (sz.trans (Nat.mul_le_mul_left C (card_le_card sub)))
  have cov : Coverage (cut M) (Nat.sqrt M) U (fun _ => budget C) := by
    intro t l r p x hp e
    have h : Nat.sqrt M ≤ M/t := (Nat.le_div_iff_mul_le (by omega)).mpr
      ((Nat.mul_le_mul_left _ r).trans (Nat.sqrt_le M))
    have pt : p ≤ t := by
      rw [e]; exact Nat.le_self_pow (by omega) _
    exact inverse_coverage hp (pt.trans (r.trans h)) cp ((Nat.le_sqrt'.mpr big).trans h)
      (good t l r p x hp e).1 (good t l r p x hp e).2
  obtain ⟨A₁,ss,out,_,kept,safe,_,nonneg,cost⟩ :=
    descending_digit_clearing_bounded u cov den
  refine ⟨rt,lo,hi,A₁,ss,out,pool_kept kept (fun z hz => (pool_spec M F z).mp hz),?_,?_⟩
  · intro z hz
    exact ⟨(safe z hz).2,selected_dvd u (safe z hz).1⟩
  have v : (M:ℝ) * ((mass (J M \ F):ℝ) - (mass A₁:ℝ)) ≤
      2 * ((∑ _ ∈ Ioc (cut M) (Nat.sqrt M), budget C : ℕ):ℝ) := by exact_mod_cast cost
  have w : 0 ≤ (mass (J M \ F):ℝ) - (mass A₁:ℝ) := by exact_mod_cast nonneg
  have mp : (100:ℝ) ≤ M := by exact_mod_cast b.1
  have l : (mass (J M \ F):ℝ) - (mass A₁:ℝ) ≤ κ M/2 := by
    apply le_of_mul_le_mul_left _ (show 0 < (M:ℝ) by linarith)
    linarith only [loss,v]
  obtain ⟨left,right⟩ := allowed_mass b a
  push_cast
  constructor <;> linarith [b.2.1]

end
end Erdos287.Scheme15Completion
