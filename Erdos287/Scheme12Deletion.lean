import Erdos287.Scheme12MainUpper

/-! Relative loss by deleting label pairs. The coefficient monotonicity
is imposed only on comparable supported tuples. -/
namespace Erdos287.Scheme12Deletion
open Finset Erdos287GapTheory.AffineSieve LocalModel PrimeConditioned Ordinary
open Scheme12AuxModel Scheme12Centered Scheme12AuxTail
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P X : ℕ} {R : ℝ}

def Decreasing (z : (ι → ℕ) → ℝ) (X P : ℕ) : Prop :=
  (∀ u ∈ support X P, 0 ≤ z u) ∧
  (∀ u ∈ support X P, ∀ v ∈ support X P, (∀ i, v i ∣ u i) → z u ≤ z v)

theorem retained (hR : ⌊R⌋₊ ≤ X) (hr : 1 ≤ R)
    {z : (ι → ℕ) → ℝ} (hz : Decreasing z X P) :
    let D := data X P R z
    (∀ w, 0 ≤ D w) ∧ ∀ w p, D w ≤ D (Function.update w p (none,false)) := by
  intro D
  have pos := Scheme11SelbergAux.mass_pos P hr
  have nn (w : Word ι X P) : 0 ≤ D w := by
    refine sum_nonneg fun u hu => sum_nonneg fun a _ => ?_
    split
    · exact div_nonneg (hz.1 _ hu) pos.le
    · exact le_rfl
  refine ⟨nn,fun w p => ?_⟩
  have exists_of_pos {f : (ι → ℕ) → ℝ} {l : Word ι X P} (h : 0 < data X P R f l) :
      ∃ u ∈ support X P, ∃ a ∈ sieveAtoms P R, encodePair u a = l := by
    by_contra! e
    exact h.ne' (sum_eq_zero fun u hu => sum_eq_zero fun a ha => if_neg (e u hu a ha))
  by_cases hw : D w ≤ 0
  · exact hw.trans (nn _)
  obtain ⟨u,hu,a,ha,rfl⟩ := exists_of_pos (lt_of_not_ge hw)
  have hd := (data_majorant (P:=P) (ι:=ι) hR (z:=fun _ => 1) (B:=1)
    (fun _ _ => by norm_num)).2 (encodePair u a) p
  rw [data_encoded hR hu ha] at hd
  obtain ⟨v,hv,b,hb,e⟩ := exists_of_pos ((one_div_pos.mpr pos).trans_le hd)
  have sub (i : ι) : v i ∣ u i := by
    rw [← restore hu i,← restore hv i]
    apply prod_dvd_prod_of_subset _ _ id
    intro q hq
    let t : PrimeIndex X P := ⟨q,assigned_good (owner v) i hq⟩
    have hh := (mem_assigned (owner v) t i).mp hq
    apply (mem_assigned _ t i).mpr
    have E := congrArg Prod.fst (congrFun e t)
    by_cases eq : t = p
    · simp [eq,encodePair] at E hh
      simp [E] at hh
    · simpa [eq,encodePair,hh] using E.symm
  unfold D
  rw [← e,data_encoded hR hu ha,data_encoded hR hv hb]
  exact div_le_div_of_nonneg_right (hz.2 _ hu _ hv sub) pos.le

theorem relative_upper {W d : ℕ} (hW : W ≠ 0) (hd : 0 < d)
    (r : Roots (Sites ι) X (preMod W (d+1))) (inj : ∀ p,Function.Injective (r p))
    (hR : ⌊R⌋₊ ≤ X) (hr : 1 ≤ R) {z : (ι → ℕ) → ℝ}
    (hz : Decreasing z X (preMod W (d+1)))
    (cap : 12*((Fintype.card ι:ℝ)+2)^2 ≤ d) :
    let P := preMod W (d+1)
    let c := 12*((Fintype.card ι:ℝ)+2)^2
    modelMean (sifted r none) (fun x => kernel r (data X P R z) x ^ 2) ≤
      (1 + 2*c/d) * (diagonal z X P / sieveMass P R) := by
  intro P c
  let D := data X P R z
  obtain ⟨pn,b⟩ := retained hR hr hz
  have hw (x : Assign ι X P) : |quadratic D x| ≤ quadratic D x :=
    (abs_of_nonneg (mul_nonneg (pn _) (pn _))).le
  have del (x : Assign ι X P) (p) :
      quadratic D x ≤ quadratic D (Function.update x p (zeroPair ι)) := by
    have step (f : Label ι × Label ι → Label ι) (hf : f (zeroPair ι) = (none,false)) :
        D (fun q => f (x q)) ≤ D (fun q => f (Function.update x p (zeroPair ι) q)) := by
      refine (b (fun q => f (x q)) p).trans_eq ?_
      congr 1
      funext q
      by_cases e : q = p <;> simp [e,hf]
    exact mul_le_mul (step Prod.fst rfl) (step Prod.snd rfl) (pn _) (pn _)
  have h := (abs_le.mp (square_tail hW hd r inj _ _ hw del cap)).2
  rw [add_mul,one_mul]
  refine (sub_le_iff_le_add'.mp h).trans (add_le_add (reference_bound hR z) ?_)
  exact mul_le_mul_of_nonneg_left (reference_bound hR z) (by positivity)

end
end Erdos287.Scheme12Deletion

