import Erdos287.Scheme13Gram
import Erdos287.Scheme13Diagonal

namespace Erdos287.Scheme13RelativeBoxes
open Finset Erdos287GapTheory.AffineSieve Transfer LocalModel Ordinary PrimeConditioned
open Scheme12Relative Scheme13Gram Scheme13Diagonal Scheme13Frame
open Scheme13BoxLaw Scheme13Normalizers Scheme13Truncation Scheme13FarPresieve
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K J P d : ℕ} {N h W : ℝ}

theorem range_cut (k : 0 < K) :
    0 < precut K ∧ ((K:ℝ)^2 ≤ precut K) ∧
    12*(K:ℝ)^2 ≤ precut K ∧ 2*(12*(K:ℝ)^2)/(precut K) ≤ 24/1000000 := by
  have p : (0:ℝ) < K := Nat.cast_pos.mpr k
  unfold precut
  push_cast
  refine ⟨by positivity,?_,?_,?_⟩
  · linarith only [sq_nonneg (K:ℝ)]
  · linarith only [sq_nonneg (K:ℝ)]
  · field_simp; norm_num

theorem rel_bound {K d : ℕ} {c b y : ℝ} (hk : 0 < K) (hd : d = precut K)
    (hc : c ≤ 2*(K:ℝ)^2)
    (h : |y-b| ≤ 2*c/d*b) (hb : 0 ≤ b) :
    (1-4/1000000)*b ≤ y ∧ y ≤ (1+4/1000000)*b := by
  have u : 2*c/d ≤ 4/1000000 := by
    rw [hd,precut,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,div_le_iff₀ (by positivity)]
    linarith
  have a := abs_le.mp (h.trans (mul_le_mul_of_nonneg_right u hb))
  constructor <;> linarith only [a.1,a.2]

theorem models (hw : J ≠ 0)
    (f : Frame (Fintype.card ι) (preMod J (precut (Fintype.card ι)+1)) N h W)
    (r : Roots ι (bound N) (preMod J (precut (Fintype.card ι)+1)))
    (inj : ∀ p, Function.Injective (r p)) :
    let P := preMod J (precut (Fintype.card ι)+1)
    let y := tensor (ι:=ι) (value N h W)
    let B := second P N h W
    let A := first P N h W
    let m₀ := modelMean full (fun x => Z r y x ^ 2)
    ((1-ε) * B^Fintype.card ι ≤ m₀ ∧ m₀ ≤ (1+ε) * B^Fintype.card ι) ∧
    ∀ m, (1-ε) * (B^(Fintype.card ι-1) * A^2) ≤
      modelMean (sifted r m) (fun x => Z r y x ^ 2) := by
  intro P y B A m₀
  have k := f.shape.kp
  obtain ⟨hd,cap,cap',_⟩ := range_cut k
  have bp : 0 < B := f.second_pos
  have ap : 0 < A := f.first_pos
  constructor
  · obtain ⟨l,u⟩ := ordinary_bounds f
    have s := ordinary_relative hw hd r inj f.decreases cap
    obtain ⟨a,b⟩ := rel_bound k rfl (by linarith only [sq_nonneg (Fintype.card ι:ℝ)] :
      (Fintype.card ι:ℝ)^2 ≤ 2*(Fintype.card ι:ℝ)^2) s
      ((mul_nonneg (by norm_num) (pow_pos bp _).le).trans l)
    change (1-2/1000000)*B^Fintype.card ι ≤ _ at l
    change _ ≤ B^Fintype.card ι at u
    unfold ε
    exact ⟨le_trans (by linarith only [l,pow_pos bp (Fintype.card ι)]) a,
      b.trans (by linarith only [u,pow_pos bp (Fintype.card ι)])⟩
  intro m
  have e : (Fintype.card (Remaining m):ℝ) = (Fintype.card ι:ℝ) - 1 := by
    rw [remaining_count,Nat.cast_sub k,Nat.cast_one]
  have cm : 2*((Fintype.card (Remaining m):ℝ)+1)*Fintype.card (Remaining m)
      ≤ 2*(Fintype.card ι:ℝ)^2 := by
    rw [e]; linarith only [Nat.cast_nonneg (α:=ℝ) (Fintype.card ι)]
  have cc := cm.trans (le_trans (by linarith only [sq_nonneg (Fintype.card ι:ℝ)]) cap')
  have l := single_bound f m
  change (1-4/1000000)*(B^(Fintype.card ι-1)*A^2) ≤ _ at l
  have p : 0 < B^(Fintype.card ι-1)*A^2 := by positivity
  have a := rel_bound k rfl cm (single_relative hw hd r inj f.decreases m cc)
    ((mul_nonneg (by norm_num) p.le).trans l)
  refine le_trans ?_ a.1
  unfold ε
  linarith only [l,p]

end
end Erdos287.Scheme13RelativeBoxes
