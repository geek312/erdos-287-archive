import Erdos287.Scheme15Boxes

namespace Erdos287.Scheme16Root
open Finset Real Filter
noncomputable section
set_option maxHeartbeats 1600000
open Scheme13RootReindex Scheme13LabelResidue Scheme13RationalShift Scheme13Mertens
open Scheme12AuxModel (Sites)
open Scheme11Grouped Scheme15Spectral
open scoped Classical

variable {ι : Type*} {B : ι → ℕ} {i j : ι} {P q p t u : ℕ}

def factors (B : ι → ℕ) (i : ι) (q t : ℕ) (a : ι) :=
  Nat.gcd q (B a * (t+q-1) + B i)

theorem at_factor (hq : 0 < q) (hp : p ∣ q) (a : ι) :
    p ∣ factors B i q t a ↔ shifted (B i) (B a) p t := by
  rw [factors,Nat.dvd_gcd_iff,and_iff_right hp,← shifted_dvd (show 0<t+q by omega)]
  have h : t+q ≡ t [MOD p] := Nat.add_modEq_left_iff.mpr hp
  unfold shifted
  exact ⟨fun m => (((h.mul_left _).add_right _).symm.trans m),
    fun m => ((h.mul_left _).add_right _).trans m⟩

theorem unique (s : System B P) (r : Root B i j P (q,t)) (h : u<q)
    (e : factors B i q t = factors B i q u) : t = u := by
  have tq : t < q := r.2.2.1
  suffices x : t ≡ u [MOD q] from by
    change t % q = u % q at x
    rwa [Nat.mod_eq_of_lt tq,Nat.mod_eq_of_lt h] at x
  have div (p : ℕ) (hp : p ∈ q.primeFactors) : t ≡ u [MOD p] := by
    obtain ⟨a,_,_,ha⟩ := r.2.2.2.2 p hp
    have pq := (Nat.mem_primeFactors.mp hp).2.1
    have eq := (at_factor (B:=B) (i:=i) (t:=t) (by omega : 0<q) pq a).mpr ha
    rw [e] at eq
    have hb := (at_factor (by omega) pq a).mp eq
    have cp := Scheme13RationalShift.unit s a ((r.2.1.of_dvd_right (dvd_mul_left _ _)).of_dvd_left pq)
    exact Nat.ModEq.cancel_left_of_coprime cp
      (Nat.ModEq.add_right_cancel' (B i) (Nat.ModEq.trans ha hb.symm))
  have all (S : Finset ℕ) (sub : S ⊆ q.primeFactors) : t ≡ u [MOD ∏ a ∈ S, a] := by
    induction S using Finset.induction_on with
    | empty => simp [Nat.ModEq,Nat.mod_one]
    | @insert a S ha ih =>
      have pr := Nat.prime_of_mem_primeFactors (sub (mem_insert_self a _))
      have sub' := (insert_subset_iff.mp sub).2
      have cp : Nat.Coprime a (∏ b ∈ S, b) := Nat.coprime_prod_right_iff.mpr fun b hb =>
        (Nat.coprime_primes pr (Nat.prime_of_mem_primeFactors (sub' hb))).mpr
          (fun f => ha (f.symm ▸ hb))
      rw [prod_insert ha,← Nat.modEq_and_modEq_iff_modEq_mul cp]
      exact ⟨div a (sub (mem_insert_self a _)),ih sub'⟩
  simpa only [Nat.prod_primeFactors_of_squarefree (show Squarefree q from r.1)] using
    all q.primeFactors (Subset.refl _)

variable [Fintype ι]
abbrev Index := (ℕ × ℕ) × ℕ

def total (F : ℕ) (s : Index) := F * (s.1.1 * s.2)

theorem count (sys : System B P) {F m : ℕ} (pos : 0 < F) (hm : 0 < m)
    (T : Finset Index) (roots : ∀ x ∈ T, Root B i j P x.1)
    (eq : ∀ x ∈ T, total F x = m) :
    T.card ≤ m.divisors.card ^ (Fintype.card ι + 1) := by
  let D := ↥m.divisors
  have inj : Nonempty (↥T ↪ D × (ι → D)) := by
    have dv (x : ↥T) : x.val.1.1 ∣ m :=
      (dvd_mul_right _ x.val.2).trans ((dvd_mul_left _ F).trans (dvd_of_eq (eq _ x.property)))
    refine ⟨⟨fun x => (⟨x.val.1.1,Nat.mem_divisors.mpr ⟨dv x,hm.ne'⟩⟩,
      fun a => ⟨factors B i x.val.1.1 x.val.1.2 a,
      Nat.mem_divisors.mpr ⟨(Nat.gcd_dvd_left _ _).trans (dv x),hm.ne'⟩⟩),?_⟩⟩
    rintro ⟨⟨⟨q,t⟩,r⟩,h⟩ ⟨⟨⟨q',u⟩,r'⟩,h'⟩ e
    have qeq : q = q' := congrArg (fun y => y.1.val) e
    subst q'
    have rt := roots _ h
    have e' : factors B i q t = factors B i q u :=
      funext (fun a => congrArg (fun y => (y.2 a).val) e)
    have teq : t = u := unique sys rt (roots _ h').2.2.1 e'
    have req : r = r' := Nat.eq_of_mul_eq_mul_left
      (show 0 < q from Nat.pos_of_ne_zero rt.1.ne_zero)
      (Nat.eq_of_mul_eq_mul_left pos ((eq _ h).trans (eq _ h').symm))
    subst t r
    rfl
  simpa only [D,Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,pow_succ,mul_comm]
    using Fintype.card_le_of_embedding inj.some

end
end Erdos287.Scheme16Root
